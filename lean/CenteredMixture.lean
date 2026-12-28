import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Centring and positivity in Section 7 of the boundary isolation paper. -/
namespace CenteredMixture
open Finset
noncomputable section

/-- Removing the two marginal terms translates the exponential interaction. -/
theorem centre (x y a W : ℝ) :
    Real.exp (x*y/W) = Real.exp (-(a^2)/W) * Real.exp (a*(x+y)/W) *
    Real.exp ((x-a)*(y-a)/W) := by
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

variable {ι : Type*} [Fintype ι]

/-- Finite (7.9). The weight need not be uniformly close to one. -/
theorem mass (x A : ι → ℝ) (ha : ∀ i, 1 ≤ A i) (hz : ∑ i, A i * x i = 0) :
    (∑ i, |x i|) + |∑ i, x i| ≤ ∑ i, |A i * x i| := by
  have he : ∑ i, (A i - 1) * x i = -(∑ i, x i) := by
    simp only [sub_mul, one_mul, sum_sub_distrib, hz, zero_sub]
  have h := abs_sum_le_sum_abs (fun i => (A i - 1) * x i) univ
  rw [he, abs_neg] at h
  apply (add_le_add_left h _).trans_eq
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (ha i)), abs_mul,
    abs_of_nonneg (zero_le_one.trans (ha i))]
  ring

/-- A skew matrix contributes no radial derivative. -/
theorem skew (S : ι → ι → ℝ) (x : ι → ℝ) (h : ∀ i j, S i j = - S j i) :
    ∑ i, x i * (∑ j, S i j * x j) = 0 := by
  suffices hh : (∑ i, x i * (∑ j, S i j * x j)) =
      -(∑ i, x i * (∑ j, S i j * x j)) by linarith
  simp_rw [mul_sum]
  conv_lhs => rw [sum_comm]
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [h j i]
  ring

/-- Divide by the positive square root of the factorial. -/
def feature (n : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-(t^2)/2) * t^n / Real.sqrt (n.factorial : ℝ)

theorem step_sqrt (n : ℕ) :
    Real.sqrt ((n+1).factorial : ℝ) =
    Real.sqrt ((n : ℝ)+1) * Real.sqrt (n.factorial : ℝ) := by
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Real.sqrt_mul (by positivity)]

theorem up (t : ℝ) (n : ℕ) :
    Real.sqrt ((n : ℝ)+1) * feature (n+1) t = t * feature n t := by
  unfold feature
  rw [step_sqrt, pow_succ]
  have h : 0 < Real.sqrt ((n : ℝ)+1) := by positivity
  field_simp
  ring

theorem base_deriv (t : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (-(x^2)/2)) (-t*Real.exp (-(t^2)/2)) t := by
  convert (((((hasDerivAt_id' t).pow 2).neg).div_const 2).exp) using 1
  norm_num
  ring

theorem first (t : ℝ) : HasDerivAt (feature 0) (-feature 1 t) t := by
  unfold feature
  simpa [mul_comm] using base_deriv t

/-- Full recurrence. The last upper neighbour is the forcing in (7.15). -/
theorem recurrence (t : ℝ) (n : ℕ) :
    HasDerivAt (feature (n+1))
      (Real.sqrt ((n : ℝ)+1) * feature n t -
       Real.sqrt (((n+1 : ℕ) : ℝ)+1) * feature (n+2) t) t := by
  rw [up t (n+1)]
  have h := ((base_deriv t).mul ((hasDerivAt_id' t).pow (n+1))).div_const
    (Real.sqrt ((n+1).factorial : ℝ))
  convert h using 1
  unfold feature
  rw [step_sqrt, Nat.cast_succ, Nat.add_sub_cancel]
  have hp : 0 < Real.sqrt ((n : ℝ)+1) := by positivity
  have hf : 0 < Real.sqrt (n.factorial : ℝ) := by positivity
  have hl : Real.sqrt ((n : ℝ)+1) * (Real.exp (-(t^2)/2) * t^n / Real.sqrt (n.factorial : ℝ)) =
      (Real.exp (-(t^2)/2) * (((n : ℝ)+1) * t^n)) /
      (Real.sqrt ((n : ℝ)+1) * Real.sqrt (n.factorial : ℝ)) := by
    apply (eq_div_iff (mul_pos hp hf).ne').2
    rw [mul_comm (Real.sqrt _ : ℝ) (_ / _), mul_assoc, ← mul_assoc (Real.sqrt _),
      ← pow_two, Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ)+1)]
    field_simp
    ring
  rw [hl]
  ring

/-- A common rotation from the first vector towards a unit vector in
its orthogonal complement preserves the corresponding two-dimensional product. -/
theorem plane (a b x y c s : ℝ) (h : c^2 + s^2 = 1) :
    (c*a-s*b)*(c*x-s*y) + (s*a+c*b)*(s*x+c*y) = a*x+b*y := by
  linarith only [congrArg (fun t => (a*x+b*y)*t) h]

/-- Positivity at the first coordinate after perturbation. -/
theorem first_margin {a b A B c s err d : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s)
    (ha : A ≤ a) (hb : b ≤ B) (hd : |d| ≤ err)
    (gap : err < c*A - s*B) : 0 < c*a-s*b+d := by
  linarith only [mul_le_mul_of_nonneg_left ha hc, mul_le_mul_of_nonneg_left hb hs,
    (abs_le.mp hd).1, gap]

/-- Positivity at each of the other coordinates. The scalar u is the
common coordinate of the unit vector in the second direction. -/
theorem other_margin {x a b A B c s u err d : ℝ} (hx : 0 ≤ x)
    (hc : c ≤ 1) (hs : 0 ≤ s) (hu : 0 ≤ u)
    (ha : A ≤ a) (hb : b ≤ B) (hd : |d| ≤ err)
    (gap : err < u*(s*A-(1-c)*B)) : 0 < x+u*(s*a-(1-c)*b)+d := by
  have h := mul_le_mul_of_nonneg_left
    (sub_le_sub (mul_le_mul_of_nonneg_left ha hs)
      (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hc))) hu
  linarith only [hx, h, (abs_le.mp hd).1, gap]

end
end CenteredMixture
