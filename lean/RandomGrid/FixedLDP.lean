import RandomGrid.FixedTail
import RandomGrid.BernLDP

/-! Large deviations for the maximum in a uniform sample of fixed size. -/
namespace RandomGrid
open Filter Finset Topology Real Coupling
noncomputable section

variable {p : ℕ → ℝ} {b : ℕ → ℕ} {γ : ℝ}

def fixedMaximumLaw (p : ℕ → ℝ) (b : ℕ → ℕ) (n : ℕ) (A : Set ℝ) :=
  fixedProb (n := n) (b n) (fun W => (M W : ℝ) / scale p n ∈ A)

theorem fixed_maximum_tail (h : Regime p) (b : ℕ → ℕ) (x : ℝ) :
    ∀ᶠ n in atTop, fixedMaximumLaw p b n (Set.Ici x) =
      fixedTail b (fun n => ⌈x * scale p n⌉₊) n := by
  filter_upwards [h.scale_top.eventually_gt_atTop 0] with n hm
  simp only [fixedMaximumLaw, fixedTail, Set.mem_Ici, le_div_iff₀ hm, Nat.ceil_le]

theorem CountInputs.fixed_ldp (H : CountInputs γ) (hg : 0 < γ) (hf : FixedSize p b)
    (h : Regime p) : GoodLDP (fixedMaximumLaw p b) (speed p) γ (threshold γ) := by
  classical
  obtain ⟨hs,hc⟩ := threshold_spec hg
  suffices ht : TailBounds (fixedMaximumLaw p b) (speed p) γ (threshold γ) from ht.ldp hg hs hc
  refine ⟨h.speed_top,?_,?_,?_,?_,?_⟩
  · filter_upwards [hf] with n hn
    intro A
    rw [fixedMaximumLaw, fixedProb_sum, ← fixed_sum hn.2.1]
    apply sum_le_sum
    intro W _
    split
    · exact le_rfl
    · unfold fixed; positivity
  · filter_upwards with n
    rw [fixedMaximumLaw, fixedProb_sum]
    simp
  · filter_upwards with n
    intro A B C hab
    unfold fixedMaximumLaw
    rw [fixedProb_sum, fixedProb_sum, fixedProb_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro W _
    have hw : 0 ≤ fixed (grid n) (b n) W := by unfold fixed; positivity
    split
    next hz =>
      rcases hab hz with hB|hC
      · rw [if_pos hB]; split <;> linarith
      · rw [if_pos hC]; split <;> linarith
    next => split <;> split <;> linarith
  · intro x hx
    have hx' := hs.trans_le hx
    have hcrit : 1 ≤ γ*x^2 := by
      rw [← hc]
      exact mul_le_mul_of_nonneg_left (by nlinarith) hg.le
    have hr := H.fixed_tail_rate hg.le hf h hx' hcrit (h.round_layer hx')
    constructor
    · intro ε he
      filter_upwards [fixed_maximum_tail h b x,hr.1 ε he] with n hn hv
      rwa [hn]
    · intro ε he
      filter_upwards [fixed_maximum_tail h b x,hr.2 ε he] with n hn hv
      rwa [hn]
  · intro t ht a ε he
    have hd : 0 < ε/2 := by positivity
    filter_upwards [hf.events h hd,H.lower_max hg h hs hc t ht a _ hd] with n hn hu
    refine (hn _).trans ((mul_le_mul_of_nonneg_left hu (exp_pos _).le).trans ?_)
    rw [← exp_add]
    exact le_of_eq (congrArg exp (by ring))

end
end RandomGrid
