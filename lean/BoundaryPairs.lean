import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Finite inequalities for the pair tests. No asymptotic estimates are assumed
by the finite comparison lemmas. The numerical bound uses the ratio in Section 1. -/
noncomputable section
namespace BoundaryPairs
open Finset Real

/-- The coefficient of the oblique term at m=n. -/
theorem height_fraction : (43:ℝ)/200 < 2*(6/π^2)-1 := by
  have hp : π^2 < (3.1416:ℝ)^2 := by
    nlinarith [pi_pos, pi_lt_d4]
  have h : (243:ℝ)/400 < 6/π^2 := by
    apply (lt_div_iff₀ (by positivity : 0 < π^2)).2
    linarith
  linarith

/-- Conditional only on the lower bound for the integrated squared density. -/
theorem axial_share (G : ℝ) (hG : 1 ≤ G) :
    (1-exp 1/4)/(1-exp 1/4+2*(2*(6/π^2)-1)*G) < (43:ℝ)/100 := by
  have hp : 0 < 1-exp 1/4 := by linarith [exp_one_lt_d9]
  have hq : 1-exp 1/4 < (321:ℝ)/1000 := by linarith [exp_one_gt_d9]
  have ho : (43:ℝ)/100 < 2*(2*(6/π^2)-1)*G := by
    nlinarith [height_fraction]
  apply (div_lt_iff₀ (by linarith : 0 < 1-exp 1/4+2*(2*(6/π^2)-1)*G)).2
  linarith

variable {ι : Type*}

/-- If an event characterizes the empty list, its discrepancy bounds TV below.
The only loss comes from positive discrepancies in the wrong direction. -/
theorem list_test (s : Finset ι) (P Q : ι → ℝ) (p0 q0 : ℝ)
    (hp : p0 + ∑ i ∈ s, P i = 1) (hq : q0 + ∑ i ∈ s, Q i = 1)
    (h0 : p0 ≤ q0) (err : ι → ℝ) (he : ∀ i ∈ s, 0 ≤ err i)
    (h : ∀ i ∈ s, Q i ≤ P i + err i) :
    let tv := (|p0-q0| + ∑ i ∈ s, |P i-Q i|)/2
    q0-p0 ≤ tv ∧ tv ≤ q0-p0 + ∑ i ∈ s, err i := by
  dsimp
  rw [abs_of_nonpos (sub_nonpos.mpr h0)]
  have hl : (∑ i ∈ s, (P i-Q i)) ≤ ∑ i ∈ s, |P i-Q i| :=
    sum_le_sum fun i _ => le_abs_self _
  have hu : (∑ i ∈ s, |P i-Q i|) ≤ ∑ i ∈ s, (P i-Q i+2*err i) := by
    apply sum_le_sum
    intro i hi
    rw [abs_le]
    constructor <;> linarith [he i hi, h i hi]
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib] at hu
  rw [sum_sub_distrib] at hl
  constructor <;> linarith

/-- Bound the discrepancy at one singleton list by the mass of larger
lists containing that pair under the reference law. -/
theorem singleton_error (p q P Q : ℝ) (h : q+Q ≤ p+P) (hq : 0 ≤ Q) :
    q ≤ p+P := by linarith

theorem discarded_mass (s : Finset ι) (j : ι → ℕ) (p : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hj : ∀ i ∈ s, 2 ≤ j i) :
    (∑ i ∈ s, p i * (j i : ℝ)) ≤ ∑ i ∈ s, p i * ((j i : ℝ)*((j i : ℝ)-1)) := by
  apply sum_le_sum
  intro i hi
  have hj' : (2:ℝ) ≤ j i := by exact_mod_cast hj i hi
  apply mul_le_mul_of_nonneg_left _ (hp i hi)
  nlinarith

/-- Sum the coordinate losses against the row masses of a pair test. -/
theorem row_loss (s : Finset ι) (N : ι → Finset ι) (r p : ι → ℝ) (D : ℝ)
    (hp : ∀ x ∈ s, 0 ≤ r x) (hd : ∀ x ∈ s, ∑ y ∈ N x, p y ≤ D) :
    (∑ x ∈ s, ∑ y ∈ N x, r x * p y) ≤ D * ∑ x ∈ s, r x := by
  rw [mul_comm D, sum_mul]
  apply sum_le_sum
  intro i hi
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (hd i hi) (hp i hi)

/-- On the complement of the rare event, log-density control suffices for
a lower bound on the probability surplus. The weights need not sum to one. -/
theorem complement_surplus (s : Finset ι) (r z : ι → ℝ) (c : ℝ)
    (hr : ∀ i ∈ s, 0 ≤ r i) (hz : ∀ i ∈ s, 0 < z i) :
    c * (∑ i ∈ s, r i) - (∑ i ∈ s, r i * |log (z i) - c|) ≤
    ∑ i ∈ s, r i * (z i - 1) := by
  rw [mul_sum, ← sum_sub_distrib]
  apply sum_le_sum
  intro i hi
  rw [mul_comm c, ← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (hr i hi)
  linarith [log_le_sub_one_of_pos (hz i hi), neg_le_abs (log (z i)-c)]

/-- Probability of at least one successful independent trial. -/
theorem union_cost (s : Finset ι) (k : ι → ℝ)
    (h : ∀ i ∈ s, k i ∈ Set.Icc (0:ℝ) 1) :
    1 - (∏ i ∈ s, (1-k i)) ≤ ∑ i ∈ s, k i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hs : ∀ i ∈ s, k i ∈ Set.Icc (0:ℝ) 1 :=
      fun i hi => h i (mem_insert_of_mem hi)
    have ht := (h x (mem_insert_self x s)).1
    have hu : (∏ i ∈ s, (1-k i)) ≤ 1 := by
      apply prod_le_one
      · exact fun i hi => sub_nonneg.mpr (hs i hi).2
      · exact fun i hi => sub_le_self _ (hs i hi).1
    rw [sum_insert hx, prod_insert hx]
    nlinarith [ih hs]

end BoundaryPairs
