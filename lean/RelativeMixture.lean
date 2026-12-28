import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Section 7 of the edge law. The coefficient identities use a tested
rank factorisation. The mass inequalities below are for finite signed
arrays, with the weights already absorbed into the entries. -/
namespace RelativeMixture
open Finset
noncomputable section

section Algebra
variable {ι α β : Type*} [Fintype ι] [DecidableEq ι]

/-- Formula (7.5). Only the tested block needs an inverse. -/
theorem reconstruct [Fintype α] [Fintype β]
    (L : Matrix α ι ℝ) (R : Matrix ι β ℝ)
    (X : Matrix ι α ℝ) (Y : Matrix β ι ℝ) (B : Matrix ι ι ℝ)
    (h : (X * (L * R) * Y) * B = 1) :
    ((L * R) * Y) * B * (X * (L * R)) = L * R := by
  have eq : (X * L) * ((R * Y) * B) = 1 := by
    simpa only [Matrix.mul_assoc] using h
  have cancel := Matrix.mul_eq_one_comm.mp eq
  calc
    _ = L * (((R * Y) * B) * (X * L)) * R := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [cancel, Matrix.mul_one]

omit [DecidableEq ι] in
/-- In the lower bound, the first two summands can be discarded modulo
the approximation space. The final term is quadratic in the two errors. -/
theorem modulo_low (G E : Matrix α ι ℝ) (H F : Matrix ι β ℝ)
    (A B M : Matrix ι ι ℝ) :
    (G * A + E) * M * (B * H + F) =
      G * (A * M * (B * H + F)) + (E * M * B) * H + E * M * F := by
  rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_add (E * M), ← add_assoc]
  simp only [Matrix.mul_assoc]

/-- The positive completion (7.8) changes only the fourth block. -/
theorem complete_block (G U : Matrix α ι ℝ) (H V : Matrix ι β ℝ)
    (A B : Matrix ι ι ℝ) (h : A * B = 1) :
    (G * A + U) * (H + B * V) = G * A * H + U * H + G * V + U * B * V := by
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, ← Matrix.mul_assoc (G * A),
    Matrix.mul_assoc G A B, h, Matrix.mul_one, ← Matrix.mul_assoc U, ← add_assoc]

end Algebra


variable {ι : Type*} [Fintype ι]

def cost (x : ι → ℝ) := (∑ i, |x i|) + |∑ i, x i|

theorem delete_bound (a b c : ι → ℝ) (hd : ∀ i, a i = 0 ∨ c i = 0) :
    cost (fun i => b i + c i) ≤ cost (fun i => a i + (b i + c i)) + 2 * ∑ i, |b i| := by
  have point (i : ι) : |b i + c i| + |a i| ≤ |a i + (b i + c i)| + 2 * |b i| := by
    rcases hd i with ha | hc
    · rw [ha, abs_zero, add_zero, zero_add]
      linarith [abs_nonneg (b i)]
    · rw [hc, add_zero]
      have hh := abs_sub (a i + b i) (b i)
      rw [add_sub_cancel_right] at hh
      linarith
  have h := sum_le_sum (s := univ) (fun i _ => point i)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum] at h
  have hm : |∑ i, (b i + c i)| ≤ |∑ i, (a i + (b i + c i))| + ∑ i, |a i| := by
    have hh := abs_sub (∑ i, (a i + (b i + c i))) (∑ i, a i)
    rw [← sum_sub_distrib] at hh
    simp only [add_sub_cancel_left] at hh
    exact hh.trans (add_le_add le_rfl (abs_sum_le_sum_abs _ _))
  unfold cost
  linarith only [h, hm]

/-- Normalisation charges the discrepancy of the total masses only once. -/
theorem normalise (x y : ι → ℝ) (hy : ∀ i, 0 ≤ y i)
    {m n : ℝ} (hm : 0 < m) (hn : 0 < n) (hx : ∑ i, x i = m) (hs : ∑ i, y i = n) :
    (∑ i, |x i / m - y i / n|) ≤ cost (fun i => x i - y i) / m := by
  have point (i : ι) :
      |x i / m - y i / n| ≤ |x i - y i| / m + y i * (|n-m| / (m*n)) := by
    have h : x i / m - y i / n = (x i - y i) / m + y i * ((n-m)/(m*n)) := by
      field_simp
      ring
    rw [h]
    apply (abs_add_le _ _).trans
    rw [abs_div, abs_mul, abs_div, abs_of_pos hm, abs_of_nonneg (hy i),
      abs_of_pos (mul_pos hm hn)]
  have hh := sum_le_sum (s := univ) fun i _ => point i
  have sum_divide : (∑ i, |x i - y i| / m) = (∑ i, |x i - y i|) / m := by
    simp only [div_eq_mul_inv, sum_mul]
  rw [sum_add_distrib, sum_divide, ← sum_mul, hs] at hh
  refine hh.trans_eq ?_
  unfold cost
  rw [sum_sub_distrib, hx, hs, abs_sub_comm n m]
  field_simp
  ring

/-- The gain from a common tilt is controlled by its distance to one. -/
theorem tilted_cost (x w : ι → ℝ) {δ : ℝ}
    (hw : ∀ i, |w i - 1| ≤ δ) (hx : ∑ i, x i = 0) :
    cost (fun i => w i * x i) ≤ (1 + 2 * δ) * ∑ i, |x i| := by
  have ha : (∑ i, |w i * x i|) ≤ (1 + δ) * ∑ i, |x i| := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    have hh := abs_add_le (w i - 1) 1
    rw [sub_add_cancel, abs_one] at hh
    linarith [hw i]
  have hb : |∑ i, w i * x i| ≤ δ * ∑ i, |x i| := by
    have h : (∑ i, (w i - 1) * x i) = ∑ i, w i * x i := by
      simp only [sub_mul, one_mul, sum_sub_distrib, hx, sub_zero]
    rw [← h, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hw i) (abs_nonneg _)
  unfold cost
  linarith only [ha, hb]


/-- A row of the cosine rotation stays positive under a small perturbation
in the sum of absolute coordinates. The reference vector is arbitrary. -/
theorem rotate_positive (row base x : ι → ℝ) (p c : ℝ)
    (hp : ∑ i, row i * base i = p) (hb : ∀ i, |row i| ≤ c)
    (h : c * (∑ i, |x i - base i|) < p) : 0 < ∑ i, row i * x i := by
  have hs : |(∑ i, row i * x i) - p| ≤ c * ∑ i, |x i - base i| := by
    rw [← hp, ← sum_sub_distrib, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_right (hb i) (abs_nonneg _)
  linarith [(abs_lt.mp (hs.trans_lt h)).1]

/-- Common tilt followed by normalisation. Both probability vectors
use the same weights. The estimate is relative to their distance. -/
theorem tilt_distance (x y w : ι → ℝ) {δ : ℝ}
    (hw : ∀ i, |w i - 1| ≤ δ) (hy : ∀ i, 0 ≤ w i * y i)
    (hx : ∑ i, x i = ∑ i, y i)
    {m n : ℝ} (hm : 0 < m) (hn : 0 < n)
    (ha : ∑ i, w i * x i = m) (hb : ∑ i, w i * y i = n) :
    (∑ i, |w i * x i / m - w i * y i / n|) ≤
      (1 + 2 * δ) * (∑ i, |x i - y i|) / m := by
  refine (normalise (fun i => w i * x i) (fun i => w i * y i) hy hm hn ha hb).trans ?_
  apply div_le_div_of_nonneg_right _ hm.le
  simp only [← mul_sub]
  exact tilted_cost (fun i => x i - y i) w hw (by rw [sum_sub_distrib, hx, sub_self])

end
end RelativeMixture
