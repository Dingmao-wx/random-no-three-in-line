import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Algebraic bounds for Section 6 of the boundary isolate paper. -/
namespace GrowingMixture
open Finset
noncomputable section

/-- The inverse moment cost in (6.2), after clearing factorials. -/
theorem inverse_factorial (k j : ℕ) (hj : j ≤ k) :
    (k.choose j)^2 * k.factorial * ((k-j).factorial)^2 =
    j.factorial * (k.descFactorial (k-j))^3 := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.choose_symm hj]
  calc
    _ = (k.choose j)^2 * (k.choose j * j.factorial * (k-j).factorial) *
          ((k-j).factorial)^2 := by rw [Nat.choose_mul_factorial_mul_factorial hj]
    _ = _ := by ring

theorem inverse_bound (k j : ℕ) (hj : j ≤ k) :
    (k.choose j)^2 * k.factorial * ((k-j).factorial)^2 ≤
    j.factorial * (k^3)^(k-j) := by
  rw [inverse_factorial k j hj, ← pow_mul, Nat.mul_comm 3, pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.descFactorial_le_pow _ _) 3)

/-- Increase the number of nodes in the binomial factor and simplify
the coefficient of r^l on the right of (6.4). -/
theorem nodal_coefficient (k m l : ℕ) (hm : m ≤ k) :
    k.factorial * ((m+l).choose l)^2 * l.factorial ≤
    (k+l).factorial * (k+l).choose l := by
  have h := Nat.choose_le_choose l (Nat.add_le_add_right hm l)
  have u := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left l k)
  rw [Nat.add_sub_cancel] at u
  calc
    _ ≤ k.factorial * ((k+l).choose l)^2 * l.factorial :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2))
    _ = _ := by rw [← u]; ring

variable {ι : Type*}

theorem weighted_test (s : Finset ι) (c m w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 < w i) (hm : 1/2 ≤ ∑ i ∈ s, c i * m i) :
    1/4 ≤ (∑ i ∈ s, (c i)^2 * w i) * ∑ i ∈ s, (m i)^2 / w i := by
  have h : (1:ℝ)/4 ≤ (∑ i ∈ s, c i * m i)^2 := by nlinarith
  refine h.trans (sum_sq_le_sum_mul_sum_of_sq_eq_mul s
    (fun i hi => mul_nonneg (sq_nonneg _) (hw i hi).le)
    (fun i hi => div_nonneg (sq_nonneg _) (hw i hi).le) ?_)
  intro i hi
  have hn := (hw i hi).ne'
  field_simp
  ring

theorem diagonal_sum (s : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) :
    (∑ i ∈ s, (a i)^2) ≤ (∑ i ∈ s, a i)^2 :=
  sum_sq_le_sq_sum_of_nonneg ha

/-- Orthogonal projection turns the kernel discrepancy into the inner
product of the two residuals. Both cross terms must vanish. -/
theorem residual (s : Finset ι) (x y u v : ι → ℝ)
    (hx : ∑ i ∈ s, (x i-u i)*v i = 0)
    (hy : ∑ i ∈ s, u i*(y i-v i) = 0) :
    (∑ i ∈ s, x i*y i) - (∑ i ∈ s, u i*v i) =
      ∑ i ∈ s, (x i-u i)*(y i-v i) := by
  calc
    _ = (∑ i ∈ s, (x i-u i)*(y i-v i)) +
        (∑ i ∈ s, (x i-u i)*v i) + (∑ i ∈ s, u i*(y i-v i)) := by
          rw [← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
          exact sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [hx,hy,add_zero,add_zero]

/-- The geometric envelope on the nonconstant coordinates. -/
theorem tail_envelope (n : ℕ) (q b : ℝ) (z : ℕ → ℝ)
    (hq : 0 ≤ q) (hu : q ≤ 1/8) (hb : 0 < b)
    (hz : ∀ i < n, |z i| ≤ q^(i+1)/b) :
    (∑ i ∈ range n, |z i|)*b*(1-q) ≤ q := by
  have h : (∑ i ∈ range n, |z i|)*b ≤ (∑ i ∈ range n, q^i)*q := by
    rw [sum_mul,sum_mul]
    refine sum_le_sum fun i hi => ?_
    rw [← pow_succ]
    exact (le_div_iff₀ hb).mp (hz i (mem_range.mp hi))
  have a := mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ 1-q)
  have e := geom_sum_mul q n
  have p : 0 ≤ q^n*q := by positivity
  linarith only [a,congrArg (· * q) e,p]

/-- The factor 2 is larger than the cosine rotation's square root of 2. -/
theorem dominates_tail (n : ℕ) (q b a : ℝ) (z : ℕ → ℝ)
    (hq : 0 ≤ q) (hu : q ≤ 1/8) (hb : 0 < b)
    (hs : b^2 = 1-q^2) (ha : b-q/b ≤ a)
    (hz : ∀ i < n, |z i| ≤ q^(i+1)/b) :
    2*(∑ i ∈ range n, |z i|) < a := by
  have u := tail_envelope n q b z hq hu hb hz
  have t : 0 ≤ (∑ i ∈ range n, |z i|)*b :=
    mul_nonneg (sum_nonneg fun _ _ => abs_nonneg _) hb.le
  have v := mul_le_mul_of_nonneg_left hu t
  have c : b-a ≤ q/b := by linarith
  have d := (le_div_iff₀ hb).mp c
  apply lt_of_mul_lt_mul_right _ hb.le
  nlinarith only [u,v,d,hs,hu,mul_le_mul_of_nonneg_left hu hq]

theorem positive_row (s : Finset ι) (z row : ι → ℝ) (c a : ℝ) (hc : 0 < c)
    (hr : ∀ i ∈ s, |row i| ≤ 2*c)
    (ha : 2*(∑ i ∈ s, |z i|) < a) :
    0 < c*a + ∑ i ∈ s, row i*z i := by
  have h : -(2*c)*(∑ i ∈ s, |z i|) ≤ ∑ i ∈ s, row i*z i := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    have u := mul_le_mul_of_nonneg_right (hr i hi) (abs_nonneg (z i))
    have v := neg_abs_le (row i*z i)
    rw [abs_mul] at v
    linarith
  linarith [mul_lt_mul_of_pos_left ha hc]

/-- Any real change of coordinates with orthonormal columns preserves
the product sum, independently of the sign check for each row. -/
theorem rotate_gram {κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (O : κ → ι → ℝ) (x y : ι → ℝ)
    (hO : ∀ i j, (∑ l, O l i*O l j) = if i=j then 1 else 0) :
    (∑ l, (∑ i, O l i*x i)*(∑ j, O l j*y j)) = ∑ i, x i*y i := by
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  have h (j : ι) : (∑ l, O l j*x j*(O l i*y i)) =
      (if j=i then 1 else 0)*x j*y i := by
    rw [← hO,sum_mul,sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  simp [h,ite_mul]

end
end GrowingMixture
