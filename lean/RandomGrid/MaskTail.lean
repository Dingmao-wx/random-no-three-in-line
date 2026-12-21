import RandomGrid.Amplification
import Mathlib.Data.Complex.ExponentialBounds

/-! Removing the environment-size exception in §5. -/
namespace RandomGrid.Coupling
open Finset Real
noncomputable section
variable {V : Type*} [DecidableEq V]

theorem mask_mgf (S : Finset V) (p : ℝ) :
    (∑ R ∈ S.powerset, bern S p R * exp R.card) = (p*exp 1 + (1-p))^S.card := by
  have h := prod_add (fun _ : V => p*exp 1) (fun _ => 1-p) S
  simp only [prod_const] at h
  rw [h]
  apply sum_congr rfl
  intro R _
  unfold bern
  rw [mul_pow, ← exp_nat_mul, mul_one]
  ring

theorem mask_upper_tail (S : Finset V) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    prob S p (fun R => 2 * S.card * p < (R.card : ℝ)) ≤
      exp (-((S.card : ℝ) * p) / 4) := by
  have hp0 := hp.1
  have hp1 := hp.2
  let μ : ℝ := S.card * p
  have ht : 0 ≤ μ := mul_nonneg (Nat.cast_nonneg _) hp0
  have h : prob S p (fun R => 2 * S.card * p < (R.card : ℝ)) * exp (2*μ) ≤
      ∑ R ∈ S.powerset, bern S p R * exp R.card := by
    rw [prob_bern, sum_mul, sum_filter]
    apply sum_le_sum
    intro R _
    have hn := bern_nonneg hp0 hp1 S R
    split
    next hr =>
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by unfold μ; linarith)) hn
    next => exact mul_nonneg hn (exp_pos _).le
  rw [mask_mgf] at h
  have h₁ : p * exp 1 + (1-p) ≤ exp (p * (exp 1 - 1)) := by
    linarith [Real.add_one_le_exp (p * (exp 1 - 1))]
  have h₂ := pow_le_pow_left₀ (add_nonneg (mul_nonneg hp0 (exp_pos _).le)
    (sub_nonneg.mpr hp1)) h₁ S.card
  rw [← exp_nat_mul] at h₂
  apply le_of_mul_le_mul_right _ (exp_pos (2*μ))
  refine (h.trans h₂).trans ?_
  rw [← exp_add, exp_le_exp, ← mul_assoc]
  change μ * (exp 1 - 1) ≤ -μ / 4 + 2 * μ
  linarith [mul_le_mul_of_nonneg_left exp_one_lt_d9.le ht]

theorem prob_split (S : Finset V) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (A B : Finset V → Prop) :
    prob S p A ≤ prob S p (fun R => B R ∧ A R) + prob S p (fun R => ¬ B R) := by
  classical
  simp only [prob, mass, integral, weight_const, mul_one, ← sum_add_distrib]
  apply sum_le_sum
  intro R _
  by_cases h : B R <;> by_cases ha : A R <;> simp [h, ha, bern_nonneg hp.1 hp.2 S R]

theorem remove_size_limit (S : Finset V) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (A : Finset V → Prop) :
    prob S p A ≤ prob S p (fun R => (R.card : ℝ) ≤ 2*S.card*p ∧ A R) +
      exp (-((S.card : ℝ)*p)/4) := by
  refine (prob_split S hp A (fun R => (R.card : ℝ) ≤ 2*S.card*p)).trans ?_
  apply add_le_add le_rfl
  simpa only [not_le] using mask_upper_tail S hp

end
end RandomGrid.Coupling
