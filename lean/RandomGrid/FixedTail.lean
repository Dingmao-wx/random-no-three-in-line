import RandomGrid.Conditioning
import RandomGrid.EntropyLimit

/-! Hit lower bound by truncation under the size-biased law. This avoids
a second coupling or a change of density in the fixed-size model. -/
namespace RandomGrid
open Finset Real Filter Topology Coupling
noncomputable section

def fixedMoment (b k : ℕ → ℕ) (q : ℝ) :=
  fixedAvg b (fun n W => momentValue (Z W (k n)) q)

def fixedTail (b k : ℕ → ℕ) (n : ℕ) :=
  fixedProb (n := n) (b n) (fun W => k n ≤ M W)

theorem fixedProb_sum {n : ℕ} (b : ℕ) (A : Finset (Point n) → Prop) [DecidablePred A] :
    fixedProb b A = ∑ W ∈ (grid n).powersetCard b, if A W then fixed (grid n) b W else 0 := by
  rw [← sum_filter]
  unfold fixedProb
  congr 1
  ext W
  simp only [mem_filter]

theorem fixedMoment_zero (b k : ℕ → ℕ) : fixedMoment b k 0 = fixedTail b k := by
  funext n
  rw [fixedTail,fixedProb_sum]
  simp only [fixedMoment,fixedAvg,hit_moment,mul_ite,mul_one,mul_zero]

theorem momentValue_nn (j : ℕ) (q : ℝ) : 0 ≤ momentValue j q := by
  unfold momentValue
  split
  · exact le_rfl
  · positivity

theorem hit_truncation {ι : Type*} (s : Finset ι) (w : ι → ℝ) (z : ι → ℕ)
    (hw : ∀ i ∈ s, 0 ≤ w i) {θ : ℝ} (ht : 0 < θ) (L : ℝ) :
    (∑ i ∈ s, w i * (z i:ℝ)) ≤
      (∑ i ∈ s, w i * momentValue (z i) 0) * exp L +
      exp (-(L*θ)) * (∑ i ∈ s, w i * momentValue (z i) (1+θ)) := by
  rw [sum_mul,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have hwi := hw i hi
  by_cases hz : z i = 0
  · simp [momentValue,hz]
  have hz' : (0:ℝ) < z i := by exact_mod_cast Nat.pos_of_ne_zero hz
  rw [momentValue,momentValue,if_neg hz,if_neg hz,rpow_zero,mul_one]
  rcases le_total (z i:ℝ) (exp L) with h|h
  · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left h hwi) (by positivity)
  refine le_add_of_nonneg_of_le (by positivity) ?_
  rw [exp_neg,inv_mul_eq_div,le_div_iff₀ (exp_pos _),exp_mul,rpow_add hz',rpow_one,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (exp_pos _).le h ht.le) hz'.le) hwi

theorem hit_lower_rate {m u v : ℕ → ℝ} {a : ℝ} (hv : Tendsto v atTop atTop)
    (hl : LowerRate v m a)
    (ht : ∀ d : ℝ, 0 < d → ∃ θ : ℝ, 0 < θ ∧ ∀ᶠ n in atTop,
      m n ≤ u n * exp (2*d*v n) + exp (-(θ*d*v n)) * m n) : LowerRate v u a := by
  intro ε he
  let d := ε/4
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨θ,hθ,ht'⟩ := ht d hd
  filter_upwards [ht',hl d hd,(hv.const_mul_atTop hd).eventually_ge_atTop 1,
    (hv.const_mul_atTop (mul_pos hθ hd)).eventually_ge_atTop 1] with n hn hm h₁ h₂
  have h₃ := mul_le_mul_of_nonneg_right (exp_neg_le_half h₂) ((exp_pos _).le.trans hm)
  have h₄ : exp (-(d*v n)) * exp ((a-d)*v n) ≤ u n * exp (2*d*v n) := by
    refine (mul_le_mul_of_nonneg_right (exp_neg_le_half h₁) (exp_pos _).le).trans ?_
    linarith
  apply le_of_mul_le_mul_right _ (exp_pos (2*d*v n))
  refine le_trans ?_ h₄
  rw [← exp_add,← exp_add]
  exact le_of_eq (congrArg exp (by unfold d; ring))

variable {p : ℕ → ℝ} {b k : ℕ → ℕ} {γ x : ℝ}

theorem CountInputs.fixed_tail_rate (H : CountInputs γ) (hg : 0 ≤ γ)
    (hf : FixedSize p b) (h : Regime p) (hx : 0 < x) (hs : 1 ≤ γ*x^2)
    (hk : Tendsto (fun n => (k n : ℝ) / scale p n) atTop (𝓝 x)) :
    ExactRate (speed p) (fixedTail b k) (rate γ x) := by
  have hm := H.fixed_mean hf h hx hk
  rw [← fixedMoment_zero]
  constructor
  · apply hit_lower_rate h.speed_top hm.1
    intro d hd
    obtain ⟨θ,a,hθ,ha,hu⟩ := H.small_excess hg h hx hs hk hd
    have hu' : UpperRate (speed p) (countMoment p k (1+θ)) a := by
      rw [countMoment_pos_order p k (by positivity)]
      exact hu
    have hu'' : UpperRate (speed p) (fixedMoment b k (1+θ)) a :=
      hf.avg_upper h (F := fun n W => momentValue (Z W (k n)) (1+θ))
        (fun _ _ => momentValue_nn _ _) hu'
    refine ⟨θ,hθ,?_⟩
    filter_upwards [relative_exp h.speed_top hu'' hm.1 ha] with n hn
    have ht := hit_truncation ((grid n).powersetCard (b n)) (fixed (grid n) (b n))
      (fun W => Z W (k n)) (fun _ _ => by unfold fixed; positivity) hθ (2*d*speed p n)
    refine ht.trans (add_le_add le_rfl ?_)
    refine (mul_le_mul_of_nonneg_left hn (exp_pos _).le).trans ?_
    rw [← mul_assoc,← exp_add,show -(2*d*speed p n*θ)+θ*d*speed p n = -(θ*d*speed p n) by ring]
  · intro ε he
    filter_upwards [hm.2 ε he] with n hn
    refine le_trans ?_ hn
    unfold fixedMoment fixedAvg fixedMean
    apply sum_le_sum
    intro W _
    apply mul_le_mul_of_nonneg_left _ (by unfold fixed; positivity)
    simp only [momentValue_zero]
    split
    next hpos => exact_mod_cast (show 1 ≤ Z W (k n) from hpos)
    next => exact Nat.cast_nonneg _

end
end RandomGrid
