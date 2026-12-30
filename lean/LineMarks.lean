import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Finite identities for line systems in Section 7 of the degree-marks draft. -/
noncomputable section
namespace LineMarks
open Finset

/-- Binomial averaging in the probability parameter. -/
def average (N : ℕ) (r : ℝ) (f : ℕ → ℝ) : ℝ :=
  ∑ k ∈ range (N+1), (N.choose k : ℝ) * r^k * (1-r)^(N-k) * f k

def basis (N i k : ℕ) : ℝ := (k.choose i : ℝ) / (N.choose i : ℝ)

/-- Inversion on each monomial, including the end degrees. -/
theorem average_basis {N i : ℕ} (hi : i ≤ N) (r : ℝ) :
    average N r (basis N i) = r^i := by
  unfold average basis
  have hN : (N.choose i : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hi).ne'
  rw [show N+1 = i+(N-i+1) by omega, sum_range_add]
  have hz : (∑ k ∈ range i, (N.choose k : ℝ) * r^k * (1-r)^(N-k) *
      ((k.choose i : ℝ) / (N.choose i : ℝ))) = 0 := by
    apply sum_eq_zero
    intro k hk
    simp [Nat.choose_eq_zero_of_lt (mem_range.mp hk)]
  rw [hz, zero_add]
  calc
    _ = r^i * (r+(1-r))^(N-i) := by
      rw [add_pow, mul_sum]
      apply sum_congr rfl
      intro k hk
      have h := mem_range.mp hk
      have e : (N.choose (i+k) : ℝ) * ((i+k).choose i : ℝ) =
          (N.choose i : ℝ) * ((N-i).choose k : ℝ) := by
        have hh := Nat.choose_mul (show i+k ≤ N by omega) (Nat.le_add_right i k)
        rw [show i+k-i = k by omega] at hh
        exact_mod_cast hh
      rw [show N-(i+k) = N-i-k by omega, pow_add]
      field_simp
      linear_combination r^i * r^k * (1-r)^(N-i-k) * e
    _ = _ := by rw [show r+(1-r) = 1 by ring, one_pow, mul_one]

/-- Right inverse for any polynomial of degree at most N. -/
theorem average_inverse (N : ℕ) (r : ℝ) (a : ℕ → ℝ) :
    average N r (fun k => ∑ i ∈ range (N+1), a i * basis N i k) =
      ∑ i ∈ range (N+1), a i * r^i := by
  unfold average
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [← average_basis (Nat.le_of_lt_succ (mem_range.mp hi)) r]
  unfold average
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  ring

/-- The inverse image of the centered quadratic, evaluated before averaging. -/
def quad (N m t : ℝ) : ℝ :=
  (t^2 - (1-2*m/N)*t - m*(1-m/N))/(1-1/N)

theorem quad_identity (N m t : ℝ) (hN : 1 < N) :
    (t^2 + (m+t)*(1-(m+t)/N) - (1-2*m/N)*t - m*(1-m/N))/(1-1/N) =
    t^2 := by
  have hn : 0 < N := by linarith
  have hd : 1-1/N ≠ 0 := by
    have : 1/N < 1 := (div_lt_one hn).mpr hN
    linarith
  apply (div_eq_iff hd).mpr
  ring

theorem quad_zero (N m : ℝ) : quad N m 0 = -m*(1-m/N)/(1-1/N) := by
  unfold quad
  ring

/-- A signed sum of small conditional replacement errors. -/
theorem mixture_bound {ι κ : Type*} (s : Finset ι) (v : Finset κ)
    (a : ι → ℝ) (q : ι → κ → ℝ) (p : κ → ℝ) (ε : ℝ)
    (hq : ∀ i ∈ s, ∑ x ∈ v, |q i x - p x| ≤ ε) :
    (∑ x ∈ v, |(∑ i ∈ s, a i * q i x) - (∑ i ∈ s, a i) * p x|) ≤
      (∑ i ∈ s, |a i|) * ε := by
  simp_rw [sum_mul, ← sum_sub_distrib, ← mul_sub]
  calc
    _ ≤ ∑ x ∈ v, ∑ i ∈ s, |a i * (q i x - p x)| := by
      exact sum_le_sum fun x _ => abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro i hi
      simp_rw [abs_mul, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (hq i hi) (abs_nonneg _)

/-- Identification of an old and a new bit at one site. U and V are
the indicators that turning on the corresponding bit would violate a test. -/
theorem identify_bit (r U V : ℝ) :
    (1-r + r*(1-U)*(1-V)) - (1-r*U)*(1-r*V) = r*(1-r)*U*V := by
  ring

/-- Cost of a line test, with a+1 available positions. -/
theorem line_factor (a : ℕ) (r : ℝ) :
    (1-r)^(a+1) + (a+1 : ℝ)*r*(1-r)^a = (1-r)^a*(1+a*r) := by
  rw [pow_succ]
  ring

/-- Second coefficient after the immigration factor removes the first moment. -/
theorem pair_coefficient {ι : Type*} (s : Finset ι) (p z : ι → ℝ)
    (joint : ι → ι → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, joint i j * z i * z j)/2 -
    (∑ i ∈ s, p i * z i)^2/2 =
    (∑ i ∈ s, ∑ j ∈ s, (joint i j - p i * p j) * z i * z j)/2 := by
  rw [sq, sum_mul, ← sub_div]
  congr 1
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  ring

theorem score_split (k h T v d residual : ℝ) :
    ((k-h+T)^2-h*(1+v)+d*(k-h)+residual)/2 =
      ((k-(h-(v+d)/2))^2-h-((v+d)/2)^2)/2 +
      (k-h)*T + (T^2-k*v)/2 + residual/2 := by
  ring

theorem exponent_gaps (α τ : ℝ) (d : ℕ)
    (hp : 0 < τ) (ha : α ≤ 1/2-τ) (hd : 3 < (d : ℝ)*τ) :
    3*α-1 ≤ α-2*τ ∧ 1+d*(α-1/2) < -2 ∧
      3*α+τ/2-1 ≤ α-3*τ/2 ∧ 2*α-1 < 0 := by
  have h := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) d)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

end LineMarks
