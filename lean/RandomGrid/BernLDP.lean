import RandomGrid.LDP

/-! Independent random grids satisfy the LDP once the mean and
restricted moment estimates are supplied. -/
namespace RandomGrid
open Finset Filter Topology Real Coupling
noncomputable section

def maximumLaw (p : ℕ → ℝ) (n : ℕ) (A : Set ℝ) : ℝ :=
  prob (grid n) (p n) (fun W => (M W : ℝ) / scale p n ∈ A)

theorem prob_cover {V : Type*} [DecidableEq V] (S : Finset V)
    {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (A B C : Finset V → Prop)
    (hc : ∀ W, A W → B W ∨ C W) : prob S u A ≤ prob S u B + prob S u C := by
  classical
  rw [prob_bern,prob_bern,prob_bern,sum_filter,sum_filter,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro W _
  have hp := bern_nonneg hu.1 hu.2 S W
  by_cases ha : A W
  · rw [if_pos ha]
    rcases hc W ha with hb|hc'
    · rw [if_pos hb]; split <;> linarith
    · rw [if_pos hc']; split <;> linarith
  · rw [if_neg ha]
    exact add_nonneg (by split <;> first | assumption | exact le_rfl) (by split <;> first | assumption | exact le_rfl)

theorem prob_inclusion {V : Type*} [DecidableEq V] (S : Finset V) {u : ℝ}
    (hu : u ∈ Set.Icc (0:ℝ) 1) {A B : Finset V → Prop} (hc : ∀ W, A W → B W) :
    prob S u A ≤ prob S u B := by
  classical
  rw [prob_bern,prob_bern]
  exact sum_le_sum_of_subset_of_nonneg (fun W hw => mem_filter.mpr ⟨(mem_filter.mp hw).1,hc W (mem_filter.mp hw).2⟩)
    (fun W _ _ => bern_nonneg hu.1 hu.2 S W)

variable {p : ℕ → ℝ} {γ s : ℝ}

theorem maximum_tail (h : Regime p) (x : ℝ) :
    ∀ᶠ n in atTop, maximumLaw p n (Set.Ici x) = tailProb p (fun n => ⌈x * scale p n⌉₊) n := by
  filter_upwards [h.scale_top.eventually_gt_atTop 0] with n hm
  unfold maximumLaw tailProb
  rw [prob_bern,sum_filter]
  unfold hitProb
  apply sum_congr rfl
  intro W _
  simp only [Set.mem_Ici,le_div_iff₀ hm,Nat.ceil_le,mul_ite,mul_one,mul_zero]

theorem CountInputs.lower_max (H : CountInputs γ) (hg : 0 < γ) (h : Regime p)
    (hs : 0 < s) (hc : γ*s^2 = 1) (t : ℝ) (ht : t < s) (b : ℝ) :
    UpperRate (speed p) (fun n => maximumLaw p n (Set.Iic t)) b := by
  obtain ⟨x,hx,hxs⟩ := exists_between (max_lt ht hs)
  have hx' := (le_max_right _ _).trans_lt hx
  have htx := (le_max_left _ _).trans_lt hx
  have hsub : γ*x^2 < 1 := by
    rw [← hc]
    exact mul_lt_mul_of_pos_left (by nlinarith) hg
  have hr : 0 < rate γ x := by unfold rate; nlinarith [mul_lt_mul_of_pos_right hsub hx']
  intro ε _
  filter_upwards [h.prob,h.scale_top.eventually_gt_atTop 0,
    H.lower_deviation hg.le h hx' hsub (h.round_layer hx') hr (-(b+ε))] with n hp hm hn
  rw [zero_mul,exp_zero,neg_mul,neg_neg] at hn
  refine le_trans (prob_inclusion _ hp ?_) hn.le
  intro W hw
  change (M W : ℝ) / scale p n ≤ t at hw
  have hlt := (div_lt_iff₀ hm).mp (hw.trans_lt htx)
  have hne : ¬ ⌈x * scale p n⌉₊ ≤ M W := by rw [Nat.ceil_le]; exact not_le.mpr hlt
  rw [← hit_iff] at hne
  have hz := Nat.eq_zero_of_not_pos hne
  simp [hz]

theorem CountInputs.ldp (H : CountInputs γ) (hg : 0 < γ) (h : Regime p) :
    GoodLDP (maximumLaw p) (speed p) γ (threshold γ) := by
  obtain ⟨hs,hc⟩ := threshold_spec hg
  suffices ht : TailBounds (maximumLaw p) (speed p) γ (threshold γ) from ht.ldp hg hs hc
  refine ⟨h.speed_top,?_,?_,?_,?_,H.lower_max hg h hs hc⟩
  · filter_upwards [h.prob] with n hn
    intro A
    classical
    unfold maximumLaw
    rw [prob_bern, ← bern_sum (grid n) (p n)]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun W _ _ =>
      bern_nonneg hn.1 hn.2 _ W)
  · filter_upwards with n
    unfold maximumLaw
    rw [prob_bern]
    simp
  · filter_upwards [h.prob] with n hn
    intro A B C hab
    exact prob_cover _ hn _ _ _ (fun _ hw => hab hw)
  · intro x hx
    have hx' := hs.trans_le hx
    have hcrit : 1 ≤ γ*x^2 := by
      rw [← hc]
      exact mul_le_mul_of_nonneg_left (by nlinarith) hg.le
    have hr := H.tail_rate hg.le h hx' hcrit (h.round_layer hx')
    constructor
    · intro ε he
      filter_upwards [maximum_tail h x,hr.1 ε he] with n hn hv
      rwa [hn]
    · intro ε he
      filter_upwards [maximum_tail h x,hr.2 ε he] with n hn hv
      rwa [hn]

end
end RandomGrid
