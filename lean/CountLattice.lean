import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Conditional resampling, count offsets and harmonic comparison for Section 6.5. -/
noncomputable section
namespace CountLattice
open Finset
variable {ι : Type*}

/-- a,b,r are the probabilities of zero, one and at least two points on a line.
Keep one of the occupants, if any, with this probability. -/
def keep (a b r : ℝ) := b / (a+b) / (b+r)

theorem keep_valid (a b r : ℝ) (ha : 0 ≤ a) (hb : 0 < b)
    (hr : 0 ≤ r) (hs : a+b+r = 1) :
    0 ≤ keep a b r ∧ keep a b r ≤ 1 ∧ 1-keep a b r ≤ r/(b+r) := by
  have h : 0 < a+b := by linarith
  have k : 0 < b+r := by linarith
  unfold keep
  refine ⟨div_nonneg (div_nonneg hb.le h.le) k.le, ?_, ?_⟩
  · apply (div_le_iff₀ k).mpr
    apply (div_le_iff₀ h).mpr
    nlinarith [congrArg (fun z : ℝ => z*b) hs, mul_nonneg ha hr]
  · rw [sub_le_iff_le_add, ← add_div]
    apply (le_div_iff₀ k).mpr
    have u : b ≤ b / (a+b) := (le_div_iff₀ h).mpr (by
      nlinarith [show a+b ≤ 1 by linarith])
    linarith

theorem keep_law (a b r : ℝ) (hb : 0 < b) (hr : 0 ≤ r) :
    (b+r)*keep a b r = b/(a+b) := by
  unfold keep
  exact mul_div_cancel₀ _ (show b+r ≠ 0 by linarith)

/-- From a loss estimate and a signed increase in the marginal to a mismatch estimate. -/
theorem mismatch (loss gain mass cap err : ℝ)
    (hl : loss ≤ cap) (h : mass - loss + gain ≤ mass + err) :
    loss + gain ≤ 2*cap + err := by linarith

/-- For a finite coupling, u and v are the two values of a suffix difference test.
When the suffix agrees the two values must coincide. -/
theorem coupled_test (s : Finset ι) (w u v : ι → ℝ) (bad : ι → Prop)
    [DecidablePred bad] (hw : ∀ i ∈ s, 0 ≤ w i)
    (hu : ∀ i ∈ s, |u i| ≤ 1) (hv : ∀ i ∈ s, |v i| ≤ 1)
    (he : ∀ i ∈ s, ¬ bad i → u i = v i) :
    |(∑ i ∈ s, w i*u i) - ∑ i ∈ s, w i*v i| ≤
      2 * ∑ i ∈ s, (if bad i then w i else 0) := by
  rw [← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i hi
  by_cases h : bad i
  · rw [if_pos h, ← mul_sub, abs_mul, abs_of_nonneg (hw i hi), mul_comm 2]
    exact mul_le_mul_of_nonneg_left
      ((abs_sub _ _).trans (by linarith [hu i hi, hv i hi])) (hw i hi)
  · simp [h, he i hi h]

theorem replacements (f : ℕ → ℝ) (p cost : ℕ → ℝ) (n : ℕ)
    (h : ∀ i < n, |f (i+1)-f i| ≤ 2*p i*cost i) :
    |f n - f 0| ≤ ∑ i ∈ range n, 2*p i*cost i := by
  rw [← sum_range_sub f n]
  exact (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun i hi => h i (mem_range.mp hi))

/-- Form of the exact offset, retaining the linear term due to rounding. -/
theorem complete_square (k h A B β : ℝ) (he : 2*A*(h-β) = B) :
    A*((k-h)^2-h) + B*(k-h) = A*((k-β)^2-h-(h-β)^2) := by
  rw [← he]
  ring

theorem distance_product (k β z : ℝ) :
    |(k-β)^2-z^2| = abs (|k-β|-z) * abs (|k-β|+z) := by
  rw [← abs_mul, mul_comm, ← sq_sub_sq, sq_abs]

theorem two_roots (j β : ℝ) :
    β + |j-β| = j ∧ β - |j-β| = 2*β-j ∨
    β - |j-β| = j ∧ β + |j-β| = 2*β-j := by
  rcases le_total β j with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    left
    constructor <;> ring
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    right
    constructor <;> ring

theorem periodic_pair (P : ℝ → ℝ) (j β : ℝ)
    (hj : ∀ t : ℝ, P (t+j) = P t) :
    P (β+|j-β|) + P (β-|j-β|) = P 0 + P (2*β) := by
  have h : P j = P 0 := by simpa using hj 0
  have h' : P (2*β-j) = P (2*β) := by rw [← hj (2*β-j), sub_add_cancel]
  rcases two_roots j β with ⟨l,r⟩|⟨l,r⟩
  · rw [l,r,h,h']
  · rw [l,r,h,h',add_comm]

/-- Infinite Fourier comparison. The input supplies convergence at the two arguments. -/
theorem harmonic_max (a phase : ℕ → ℝ) (x y : ℝ)
    (ha : ∀ m, 0 ≤ a m) (hx : HasSum (fun m => a m * Real.cos (phase m)) x)
    (hy : HasSum a y) : x ≤ y := by
  exact hasSum_le (fun m => mul_le_of_le_one_right (ha m) (Real.cos_le_one _)) hx hy

theorem harmonic_strict (a phase : ℕ → ℝ) (x y : ℝ) (j : ℕ)
    (ha : ∀ m, 0 ≤ a m) (hj : 0 < a j) (hp : Real.cos (phase j) < 1)
    (hx : HasSum (fun m => a m * Real.cos (phase m)) x)
    (hy : HasSum a y) : x < y := by
  exact hasSum_lt (fun m => mul_le_of_le_one_right (ha m) (Real.cos_le_one _))
    (mul_lt_of_lt_one_right hj hp) hx hy

/-- The root separation bound survives when both roots approach the vertex. -/
theorem root_tail (v z r : ℝ) (hz : 0 ≤ z) (hr : r ≤ abs (|v|-z)) :
    |v| + r ≤ 2*(|v|+z) := by
  have h : abs (|v|-z) ≤ |v| + z := by
    apply abs_le.mpr
    constructor <;> linarith [abs_nonneg v]
  linarith

end CountLattice
