import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! A finite version of (4.1) and score identities for degree marks. -/
noncomputable section
namespace DegreeMarks
open Finset
variable {ι : Type*}

/-- The linear interpolation error for x squared. -/
def H (x : ℝ) := Int.fract x * (1 - Int.fract x)

theorem H_bounds (x : ℝ) : 0 ≤ H x ∧ H x ≤ 1/4 := by
  unfold H
  exact ⟨mul_nonneg (Int.fract_nonneg x) (sub_nonneg.mpr (Int.fract_lt_one x).le),
    by nlinarith [sq_nonneg (Int.fract x - 1/2)]⟩

theorem H_period (x : ℝ) (j : ℤ) : H (j+x) = H x := by
  simp only [H, Int.fract_intCast_add]

theorem H_even (x : ℝ) : H (-x) = H x := by
  unfold H
  by_cases h : Int.fract x = 0
  · rw [Int.fract_neg_eq_zero.mpr h, h]
  · rw [Int.fract_neg h]
    ring

theorem H_zero (x : ℝ) : H x = 0 ↔ ∃ z : ℤ, x = z := by
  constructor
  · intro h
    have k : Int.fract x = 0 :=
      (mul_eq_zero.mp h).resolve_right (sub_pos.mpr (Int.fract_lt_one x)).ne'
    exact ⟨⌊x⌋, sub_eq_zero.mp k⟩
  · rintro ⟨z, rfl⟩
    simp [H]

/-- Sum of |j-x| over j = -n,...,n with the origin counted once. -/
def span (n : ℕ) (x : ℝ) :=
  |x| + ∑ i ∈ range n, (|x-((i:ℝ)+1)| + |x+((i:ℝ)+1)|)

theorem span_step (n : ℕ) (x : ℝ) :
    span (n+1) x = span n x + (|x-((n:ℝ)+1)| + |x+((n:ℝ)+1)|) := by
  simp only [span, sum_range_succ, add_assoc]

theorem span_even (n : ℕ) (x : ℝ) : span n (-x) = span n x := by
  unfold span
  rw [abs_neg]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [show -x-((i:ℝ)+1) = -(x+((i:ℝ)+1)) by ring,
      show -x+((i:ℝ)+1) = -(x-((i:ℝ)+1)) by ring, abs_neg, abs_neg, add_comm]

theorem span_right (n : ℕ) (x : ℝ) (hx : (n:ℝ) ≤ x) :
    span n x = (2*(n:ℝ)+1)*x := by
  induction n with
  | zero =>
    have h : 0 ≤ x := by simpa using hx
    simp [span, abs_of_nonneg h]
  | succ n ih =>
    push_cast at hx ⊢
    rw [span_step, ih (by linarith), abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])]
    ring

theorem span_inside (n : ℕ) (x : ℝ) (hx : 0 ≤ x) (hn : x ≤ n) :
    span n x = (n:ℝ)*(n+1) + x^2 + H x := by
  induction n with
  | zero =>
    have h : x = 0 := le_antisymm (by simpa using hn) hx
    simp [span, h, H]
  | succ n ih =>
    push_cast at hn ⊢
    rw [span_step, abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
    by_cases h : x ≤ n
    · rw [ih h]
      ring
    by_cases k : x = n+1
    · have hz : H x = 0 := (H_zero x).mpr ⟨((n+1:ℕ):ℤ), by push_cast; exact k⟩
      rw [span_right n x (by linarith), hz, k]
      ring
    rw [span_right n x (by linarith)]
    have e : Int.fract x = x - n := by
      apply Int.fract_eq_iff.mpr
      refine ⟨by linarith, ?_, ⟨(n:ℤ), ?_⟩⟩
      · linarith [lt_of_le_of_ne hn k]
      · push_cast
        ring
    unfold H
    rw [e]
    ring

theorem span_formula (n : ℕ) (x : ℝ) (hx : |x| ≤ n) :
    span n x = (n:ℝ)*(n+1) + x^2 + H x := by
  rcases le_total 0 x with h|h
  · exact span_inside n x h (le_trans (le_abs_self x) hx)
  · have k := span_inside n (-x) (by linarith) (by linarith [(abs_le.mp hx).1])
    rw [span_even, neg_sq, H_even] at k
    exact k

/-- Finite centered law, with a common cutoff containing all the shifted supports.
The offset in each summand is k-t. The mark enters with a plus sign. -/
theorem periodic_identity (s : Finset ι) (p X : ι → ℝ) (n : ℕ) (t : ℝ)
    (hp : ∑ i ∈ s, p i = 1) (hc : ∑ i ∈ s, p i*X i = 0)
    (ht : |t| ≤ n) (hx : ∀ i ∈ s, |t-X i| ≤ n) :
    (∑ i ∈ s, p i * (span n (t-X i) - span n t)) =
      (∑ i ∈ s, p i*(X i)^2) + (∑ i ∈ s, p i*H (t-X i)) - H t := by
  calc
    _ = ∑ i ∈ s, ((p i*(X i)^2 + p i*H (t-X i)) -
        (2*t*(p i*X i) + H t*p i)) := by
      apply sum_congr rfl
      intro i hi
      rw [span_formula n _ (hx i hi), span_formula n _ ht]
      ring
    _ = _ := by
      rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum,
          ← mul_sum, hc, hp]
      ring

theorem variance_error (s : Finset ι) (p X : ι → ℝ) (t : ℝ)
    (hp : ∑ i ∈ s, p i = 1) (hn : ∀ i ∈ s, 0 ≤ p i) :
    |(∑ i ∈ s, p i*H (t-X i)) - H t| ≤ 1/4 := by
  have lo : 0 ≤ ∑ i ∈ s, p i*H (t-X i) :=
    sum_nonneg fun i hi => mul_nonneg (hn i hi) (H_bounds _).1
  have up : (∑ i ∈ s, p i*H (t-X i)) ≤ 1/4 := by
    calc
      _ ≤ ∑ i ∈ s, p i*(1/4) := sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (H_bounds _).2 (hn i hi)
      _ = _ := by rw [← sum_mul, hp, one_mul]
  exact abs_le.mpr (by constructor <;> linarith [(H_bounds t).1, (H_bounds t).2])

theorem score_split (k h v e r T β : ℝ) (hc : β = h - (v-2*e-r)/2) :
    ((k-h+T)^2 - h*(1+v) - 2*e*(k-h+T) - r*(k-h))/2 =
    ((k-β)^2 - h - (h-β)^2)/2 + (k-h-e)*T + (T^2-k*v)/2 := by
  rw [hc]
  ring

theorem scale_bracket (α γ : ℝ) (h : 4*α < γ) :
    ∃ t : ℝ, α < t ∧ 2*t-γ+2*α < 0 := by
  exact ⟨γ/4, by linarith, by linarith⟩

theorem zero_phase (s : Finset ι) (p X : ι → ℝ) (hn : ∀ i ∈ s, 0 < p i) :
    (∑ i ∈ s, p i * H (-X i)) = 0 ↔ ∀ i ∈ s, ∃ z : ℤ, X i = z := by
  have h : ∀ i ∈ s, 0 ≤ p i * H (-X i) := fun i hi =>
    mul_nonneg (hn i hi).le (H_bounds _).1
  rw [sum_eq_zero_iff_of_nonneg h]
  constructor
  · intro he i hi
    have u := (mul_eq_zero.mp (he i hi)).resolve_left (hn i hi).ne'
    rw [H_even] at u
    exact (H_zero _).mp u
  · intro he i hi
    rw [H_even, (H_zero _).mpr (he i hi), mul_zero]

theorem interpolation_window (α γ stepPower : ℝ) (R : ℕ)
    (hs : 2*stepPower < γ-2*α) (hr : 2*stepPower < R*(stepPower-α)) :
    2*stepPower-γ+2*α < 0 ∧ 2*stepPower-R*(stepPower-α) < 0 := by
  constructor <;> linarith

end DegreeMarks
