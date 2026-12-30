import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Matrix and coefficient identities in the isolate expansion. -/
noncomputable section
namespace IsolateExpansion
open Finset
variable {ι : Type*}

/-- The factorial-moment functional on the centred quadratic. -/
theorem quadratic (m n : ℝ) (hn : n ≠ 0) (h : n-1 ≠ 0) :
    m*(m-1)/(n*(n-1)) - (m/n)^2 = -(m/n)*(1-m/n)/(n-1) := by
  field_simp
  ring

def shift (m b c : ℝ) := -(b^2-b+c)/(2*m)

theorem shift_pair (m x y a b : ℝ) :
    shift m (x+y) (a+b) - shift m x a - shift m y b = -x*y/m := by
  by_cases h : m = 0
  · simp [shift, h]
  unfold shift
  field_simp
  ring

def bern (m t c a : ℝ) := (t^2*c-t*a)/m
def fixed (m t c a ρ : ℝ) := bern m t c a - (1-t*ρ)^2/m
def interaction (m t c a ρ : ℝ) := (t^2*(c-ρ^2)-t*(a-ρ))/m

theorem bern_decomposition (m t c a ρ : ℝ) :
    bern m t c a = (ρ^2*t^2-ρ*t)/m + interaction m t c a ρ := by
  unfold bern interaction
  ring

theorem fixed_decomposition (m t c a ρ : ℝ) :
    fixed m t c a ρ = (ρ*t-1)/m + interaction m t c a ρ := by
  unfold fixed bern interaction
  ring

variable (s : Finset ι) (w : ι → ℝ) (A : ι → ι → ℝ)

def common (x y : ι) := ∑ z ∈ s, w z * (A x z * A y z)

theorem gram_identity (hw : ∑ z ∈ s, w z = 1) (ρ : ℝ)
    (ha : ∀ x, ∑ z ∈ s, w z * A x z = ρ) (x y : ι) :
    ∑ z ∈ s, w z * ((A x z - ρ)*(A y z - ρ)) = common s w A x y - ρ^2 := by
  unfold common
  calc
    _ = ∑ z ∈ s, (w z * (A x z*A y z) - w z * A x z * ρ -
        w z * A y z * ρ + w z * ρ^2) := by
      apply sum_congr rfl
      intro z _
      ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul,
        ← sum_mul, ha, ha, hw]
      ring

theorem common_row (ρ : ℝ) (ha : ∀ x, ∑ z ∈ s, w z * A x z = ρ)
    (hs : ∀ x y, A x y = A y x) (x : ι) :
    ∑ y ∈ s, w y * common s w A x y = ρ^2 := by
  unfold common
  simp_rw [mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ z ∈ s, (w z * A x z) * ∑ y ∈ s, w y * A z y := by
      apply sum_congr rfl
      intro z _
      rw [mul_sum]
      apply sum_congr rfl
      intro y _
      rw [hs y z]
      ring
    _ = _ := by
      simp_rw [ha]
      rw [← sum_mul, ha, sq]

theorem fixed_row (hw : ∑ z ∈ s, w z = 1) (ρ : ℝ)
    (ha : ∀ x, ∑ z ∈ s, w z * A x z = ρ)
    (hs : ∀ x y, A x y = A y x) (m t : ℝ) (x : ι) :
    ∑ y ∈ s, w y * fixed m t (common s w A x y) (A x y) ρ = (ρ*t-1)/m := by
  calc
    _ = ∑ y ∈ s, (w y * ((ρ*t-1)/m) +
        w y * common s w A x y * (t^2/m) - w y * A x y * (t/m) -
        w y * ((ρ^2*t^2-ρ*t)/m)) := by
      apply sum_congr rfl
      intro y _
      unfold fixed bern
      ring
    _ = _ := by
      rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib, ← sum_mul, ← sum_mul,
        ← sum_mul, ← sum_mul, hw, ha, common_row s w A ρ ha hs x]
      ring

theorem gram_eigenvector (U : ι → ι → ℝ) (v : ι → ℝ) (t : ℝ)
    (hs : ∀ i j, U i j = U j i)
    (he : ∀ i ∈ s, ∑ j ∈ s, U i j * v j = t * v i) (i : ι) (hi : i ∈ s) :
    ∑ j ∈ s, (∑ k ∈ s, U i k * U j k) * v j = t^2 * v i := by
  simp_rw [sum_mul]
  rw [sum_comm]
  calc
    _ = ∑ k ∈ s, U i k * (t * v k) := by
      apply sum_congr rfl
      intro k hk
      rw [← he k hk, mul_sum]
      apply sum_congr rfl
      intro j _
      rw [hs j k, mul_assoc]
    _ = t * ∑ k ∈ s, U i k * v k := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      ring
    _ = _ := by rw [he i hi, sq, mul_assoc]

/-- The first half of the spectral comparison, with R the normalized Gram
matrix and v a unit eigenvector of R with eigenvalue t². -/
theorem spectral_lower (R : ι → ι → ℝ) (v : ι → ℝ) (t cap : ℝ)
    (hv : ∑ i ∈ s, (v i)^2 = 1)
    (he : ∀ i ∈ s, ∑ j ∈ s, R i j * v j = t^2 * v i)
    (hb : ∀ i ∈ s, ∀ j ∈ s, |R i j| ≤ cap) :
    t^4 ≤ cap * ∑ i ∈ s, ∑ j ∈ s, |R i j| := by
  calc
    _ = ∑ i ∈ s, (t^2 * v i)^2 := by
      simp_rw [mul_pow]
      rw [← mul_sum, hv]
      ring
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, (R i j)^2 := by
      apply sum_le_sum
      intro i hi
      rw [← he i hi]
      simpa only [hv, mul_one] using sum_mul_sq_le_sq_mul_sq s (R i) v
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      rw [mul_sum]
      apply sum_le_sum
      intro j hj
      simpa only [← sq, sq_abs] using mul_le_mul_of_nonneg_right (hb i hi j hj)
        (abs_nonneg (R i j))

theorem spectral_upper (U : ι → ι → ℝ) (t : ℝ)
    (hop : ∀ v : ι → ℝ, ∑ i ∈ s, (∑ j ∈ s, U i j * v j)^2 ≤
      t^2 * ∑ j ∈ s, (v j)^2) :
    (∑ i ∈ s, ∑ j ∈ s, |∑ k ∈ s, U i k * U j k|)^2 ≤
      (s.card:ℝ)^2 * (t^2 * ∑ j ∈ s, ∑ k ∈ s, (U j k)^2) := by
  let R := fun i j => ∑ k ∈ s, U i k * U j k
  have hcs (f : ι → ℝ) : (∑ i ∈ s, f i)^2 ≤ (s.card:ℝ) * ∑ i ∈ s, (f i)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) f
  apply le_trans (hcs (fun i => ∑ j ∈ s, |R i j|))
  rw [sq (s.card:ℝ), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ i ∈ s, (s.card:ℝ) * ∑ j ∈ s, (R i j)^2 := by
      apply sum_le_sum
      intro i _
      simpa only [sq_abs] using hcs (fun j => |R i j|)
    _ ≤ _ := by
      rw [← mul_sum, sum_comm, mul_sum s _ (t^2)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro j _
      exact hop (U j)

end IsolateExpansion
