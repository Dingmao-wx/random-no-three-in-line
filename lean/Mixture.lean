import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite parts of the best-mixture argument, Section 5 of edge-law.
A and B are the two test matrices (the second already transposed).
C and D are the complementary factors. -/
namespace Conditioning.Mixture
open Finset

theorem missing_block {ι α β : Type*} [Fintype ι] [DecidableEq ι]
    (A B Ai Bi : Matrix ι ι ℝ) (C : Matrix α ι ℝ) (D : Matrix ι β ℝ)
    (ha : Ai * A = 1) (hb : B * Bi = 1) :
    (C * B) * (Bi * Ai) * (A * D) = C * D := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Ai A D, ha, Matrix.one_mul]
  rw [← Matrix.mul_assoc B Bi D, hb, Matrix.one_mul]

theorem dual_bound {ι : Type*} (s : Finset ι) (p g a u : ι → ℝ) (b : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hu : ∀ i ∈ s, |u i| ≤ 1)
    (hm : ∑ i ∈ s, p i * g i = ∑ i ∈ s, p i * a i)
    (hc : ∑ i ∈ s, p i * (u i - b) * a i = 0) :
    |∑ i ∈ s, p i * (u i - b) * g i| ≤ ∑ i ∈ s, p i * |g i - a i| := by
  have he : (∑ i ∈ s, p i * (u i - b) * g i) =
      ∑ i ∈ s, p i * u i * (g i - a i) := by
    calc
      _ = (∑ i ∈ s, p i * u i * (g i - a i)) +
          (∑ i ∈ s, p i * (u i - b) * a i) +
          b * ((∑ i ∈ s, p i * a i) - ∑ i ∈ s, p i * g i) := by
            rw [← sum_sub_distrib, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
            apply sum_congr rfl
            intros
            ring
      _ = _ := by rw [hc, hm]; ring
  rw [he]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i hi
  rw [abs_mul, abs_mul, abs_of_nonneg (hp i hi)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (hp i hi) (hu i hi)) (abs_nonneg _)

theorem interaction {x y mx my : ℝ} :
    x * y - (x * my + mx * y - mx * my) = (x - mx) * (y - my) := by ring

end Conditioning.Mixture
