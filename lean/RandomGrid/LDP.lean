import RandomGrid.MaximumLimit

/-! A real-valued formulation of the LDP that permits zero probabilities.
On closed sets every finite upper bound on -I is an upper rate. On open
sets every point of finite cost supplies a lower rate. This includes a
superexponential bound when a closed set has no point of finite cost. -/
namespace RandomGrid
open Filter Topology Real Set
noncomputable section

structure TailBounds (P : ℕ → Set ℝ → ℝ) (v : ℕ → ℝ) (γ s : ℝ) : Prop where
  grows : Tendsto v atTop atTop
  unit : ∀ᶠ n in atTop, ∀ A, P n A ≤ 1
  empty : ∀ᶠ n in atTop, P n ∅ = 0
  cover : ∀ᶠ n in atTop, ∀ A B C, A ⊆ B ∪ C → P n A ≤ P n B + P n C
  upper : ∀ x ≥ s, ExactRate v (fun n => P n (Ici x)) (rate γ x)
  lower : ∀ t < s, ∀ b, UpperRate v (fun n => P n (Iic t)) b

structure GoodLDP (P : ℕ → Set ℝ → ℝ) (v : ℕ → ℝ) (γ s : ℝ) : Prop where
  grows : Tendsto v atTop atTop
  good : ∀ L : ℝ, IsCompact {x | s ≤ x ∧ γ*x^3-x ≤ L}
  upper : ∀ A, IsClosed A → ∀ b, (∀ x ∈ A, s ≤ x → rate γ x ≤ b) →
    UpperRate v (fun n => P n A) b
  lower : ∀ A, IsOpen A → ∀ x ∈ A, s ≤ x → LowerRate v (fun n => P n A) (rate γ x)

variable {v f g u : ℕ → ℝ} {P : ℕ → Set ℝ → ℝ} {γ s x y b a : ℝ}

theorem upper_cover (hv : Tendsto v atTop atTop) (hf : UpperRate v f b)
    (hg : UpperRate v g b) (hu : ∀ᶠ n in atTop, u n ≤ f n + g n) :
    UpperRate v u b := by
  intro ε he
  have hh : 0 < ε/2 := by positivity
  filter_upwards [hf _ hh,hg _ hh,hu,(hv.const_mul_atTop hh).eventually_ge_atTop 1]
    with n h₁ h₂ h₃ h₄
  have h₅ : exp ((b+ε/2)*v n) ≤ 1/2 * exp ((b+ε)*v n) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (exp_neg_le_half h₄) (exp_pos _).le)
    rw [← exp_add]
    exact le_of_eq (congrArg exp (by ring))
  linarith

theorem lower_subtract (hv : Tendsto v atTop atTop) (hf : LowerRate v f a)
    (hg : UpperRate v g b) (hb : b < a) (hu : ∀ᶠ n in atTop, f n ≤ u n + g n) :
    LowerRate v u a := by
  intro ε he
  let d := min (ε/2) ((a-b)/3)
  have hd : 0 < d := lt_min (by positivity) (by linarith)
  have h₁ : d ≤ ε/2 := min_le_left _ _
  have h₂ : d ≤ (a-b)/3 := min_le_right _ _
  filter_upwards [hf _ hd,hg _ hd,hu,(hv.const_mul_atTop hd).eventually_ge_atTop 1,
    hv.eventually_gt_atTop 0] with n hl hr h₃ h₄ hn
  have aux (t : ℝ) (ht : t ≤ a-d-d) :
      exp (t*v n) ≤ 1/2 * exp ((a-d)*v n) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (exp_neg_le_half h₄) (exp_pos _).le)
    rw [← exp_add,exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right ht hn.le]
  linarith [aux (a-ε) (by linarith),aux (b+d) (by linarith)]

theorem rate_strict (hg : 0 < γ) (hs : 0 < s) (hc : γ*s^2 = 1)
    (hx : s ≤ x) (hy : x < y) : rate γ y < rate γ x := by
  have hp := hs.trans_le hx
  have hq := hp.trans hy
  have h₁ : s^2 < y^2+x*y+x^2 := by nlinarith [mul_pos hp hq]
  have h₂ : 0 < γ*(y^2+x*y+x^2)-1 := sub_pos.mpr (hc ▸ mul_lt_mul_of_pos_left h₁ hg)
  unfold rate
  linarith [mul_pos (sub_pos.mpr hy) h₂]

theorem compact_cost (hg : 0 < γ) (hs : 0 < s) (hc : γ*s^2 = 1) (L : ℝ) :
    IsCompact {x | s ≤ x ∧ γ*x^3-x ≤ L} := by
  apply (isCompact_Icc (a := s) (b := max (s+1) (L/γ))).of_isClosed_subset
  · exact isClosed_Ici.inter (isClosed_le (by fun_prop : Continuous fun x : ℝ => γ*x^3-x)
      continuous_const)
  intro z hz
  change s ≤ z ∧ γ*z^3-z ≤ L at hz
  refine ⟨hz.1,?_⟩
  rcases le_or_gt z (s+1) with h|h
  · exact h.trans (le_max_left _ _)
  refine le_trans ((le_div_iff₀ hg).mpr ?_) (le_max_right _ _)
  have h₁ : s^2+1 ≤ z^2 := by nlinarith
  have h₂ := mul_le_mul_of_nonneg_left h₁ hg.le
  have h₃ : 1+γ ≤ γ*z^2 := by linarith
  linarith [mul_le_mul_of_nonneg_right h₃ (hs.le.trans hz.1),hz.2]

theorem TailBounds.closed (h : TailBounds P v γ s) (hc : γ*s^2 = 1)
    (A : Set ℝ) (ha : IsClosed A) (b : ℝ) (hb : ∀ x ∈ A, s ≤ x → rate γ x ≤ b) :
    UpperRate v (fun n => P n A) b := by
  by_cases hh : s ∈ A
  · have hz : rate γ s = 0 := by unfold rate; nlinarith [congrArg (fun z : ℝ => z*s) hc]
    have hb' := hz.ge.trans (hb s hh le_rfl)
    intro ε he
    filter_upwards [h.unit,h.grows.eventually_gt_atTop 0] with n hn hv
    exact (hn A).trans (one_le_exp_iff.mpr (mul_nonneg (by linarith) hv.le))
  obtain ⟨d,hd,hd'⟩ := Metric.isOpen_iff.mp ha.isOpen_compl s hh
  let B := A ∩ Ici s
  have hcov : A ⊆ Iic (s-d) ∪ B := by
    intro z hz
    by_cases hzs : s ≤ z
    · exact Or.inr ⟨hz,hzs⟩
    left
    by_contra hz'
    have hv : s-d < z := lt_of_not_ge hz'
    have hball : z ∈ Metric.ball s d := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
    exact hd' hball hz
  have hl := h.lower (s-d) (by linarith) b
  rcases B.eq_empty_or_nonempty with he|he
  · have hu : UpperRate v (fun n => P n B) b := by
      intro ε _
      filter_upwards [h.empty] with n hn
      rw [he,hn]; exact (exp_pos _).le
    exact upper_cover h.grows hl hu (h.cover.mono fun _ hn => hn _ _ _ hcov)
  have hbd : BddBelow B := ⟨s,fun _ hz => hz.2⟩
  have hi : sInf B ∈ B := (ha.inter isClosed_Ici).csInf_mem he hbd
  have hu : UpperRate v (fun n => P n (Ici (sInf B))) b := by
    intro ε he'
    filter_upwards [(h.upper _ hi.2).2 ε he',h.grows.eventually_gt_atTop 0] with n hn hv
    exact hn.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (add_le_add_right (hb _ hi.1 hi.2) _) hv.le))
  apply upper_cover h.grows hl hu
  filter_upwards [h.cover] with n hn
  apply hn
  intro z hz
  exact (hcov hz).imp_right (fun h' => csInf_le hbd h')

theorem TailBounds.ldp (h : TailBounds P v γ s) (hg : 0 < γ) (hs : 0 < s)
    (hc : γ*s^2 = 1) : GoodLDP P v γ s := by
  refine ⟨h.grows, compact_cost hg hs hc, h.closed hc, ?_⟩
  intro A ha x hx hxs
  obtain ⟨d,hd,hd'⟩ := Metric.isOpen_iff.mp ha x hx
  have hy : x < x+d := by linarith
  apply lower_subtract h.grows (h.upper _ hxs).1 (h.upper _ (hxs.trans hy.le)).2
    (rate_strict hg hs hc hxs hy)
  filter_upwards [h.cover] with n hn
  apply hn
  intro z hz
  change x ≤ z at hz
  rcases lt_or_ge z (x+d) with hz'|hz'
  · left
    apply hd'
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith
  · exact Or.inr hz'

end
end RandomGrid
