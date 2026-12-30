import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Finite certificates and real inequalities for Sections 4–6 of the capacity note. -/
noncomputable section
namespace ProjectionBounds

variable {ι κ : Type*}

/-- A signed test with a nonnegative majorant for the square root of its positive part. -/
theorem signed_cubic (x p y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : p ≤ y^2) :
    3*p*x - 2*y^3 ≤ x^3 := by
  nlinarith [mul_nonneg (sq_nonneg (x-y)) (show 0 ≤ x+2*y by linarith),
    mul_le_mul_of_nonneg_right hp hx]

theorem projection_bound (s : Finset ι) (w x p y : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hx : ∀ i ∈ s, 0 ≤ x i)
    (hy : ∀ i ∈ s, 0 ≤ y i) (hp : ∀ i ∈ s, p i ≤ y i ^ 2) :
    3*(∑ i ∈ s, w i*p i*x i) - 2*(∑ i ∈ s, w i*y i^3) ≤ ∑ i ∈ s, w i*x i^3 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i hi
  linarith only [mul_le_mul_of_nonneg_left
    (signed_cubic _ _ _ (hx i hi) (hy i hi) (hp i hi)) (hw i hi)]

/-- Exact elimination of the submeasure variable for a single linear test. -/
theorem submeasure_envelope (s : Finset ι) (w h : ι → ℝ) (c : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∀ f : ι → ℝ, (∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) →
      ∑ i ∈ s, w i * f i * h i ≤ c) ↔ ∑ i ∈ s, w i * max (h i) 0 ≤ c := by
  constructor
  · intro H
    let f : ι → ℝ := fun i => if 0 ≤ h i then 1 else 0
    have hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1 := by
      intro i _
      unfold f
      split <;> simp
    refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) (H f hf)
    intro i _
    by_cases hi : 0 ≤ h i
    · simp [f, hi, max_eq_left hi]
    · simp [f, hi, max_eq_right (le_of_not_ge hi)]
  · intro H f hf
    refine le_trans (Finset.sum_le_sum ?_) H
    intro i hi
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (hw i hi)
    calc
      _ ≤ f i * max (h i) 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) (hf i hi).1
      _ ≤ 1 * max (h i) 0 := mul_le_mul_of_nonneg_right (hf i hi).2 (le_max_right _ _)
      _ = _ := one_mul _

theorem cover (s : Finset ι) (t : Finset κ) (w b : ι → ℝ) (a cost : κ → ℝ)
    (g : κ → ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (ha : ∀ j ∈ t, 0 ≤ a j)
    (hc : ∀ i ∈ s, b i ≤ ∑ j ∈ t, a j * g j i)
    (hg : ∀ j ∈ t, ∑ i ∈ s, w i * g j i ≤ cost j) :
    ∑ i ∈ s, w i * b i ≤ ∑ j ∈ t, a j * cost j := by
  calc
    _ ≤ ∑ i ∈ s, w i * (∑ j ∈ t, a j * g j i) :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hc i hi) (hw i hi)
    _ = ∑ j ∈ t, a j * (∑ i ∈ s, w i * g j i) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    _ ≤ _ := Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hg j hj) (ha j hj)

/-- Test the collision functional on the constant and one centred function.
The hypothesis is the bound for every linear combination of those two tests. -/
theorem gram_one (d v χ : ℝ) (hv : 0 < v)
    (H : ∀ a b : ℝ, (a+b*d)^2 ≤ χ*(a^2+b^2*v)) : d^2 ≤ (χ-1)*v := by
  apply le_of_mul_le_mul_right _ (show 0 < v+d^2 by linarith [sq_nonneg d])
  nlinarith only [H v d]

theorem spline_cubic (x y : ℝ) :
    4*(x^3 + 3*x^2*(y-x)/2 + x*(y-x)^2 + (y-x)^3/4) = (x+y)*(x^2+y^2) := by
  ring

/-- The outward-rounded flat test and trial energy suffice for the stated bracket. -/
theorem energy_bounds (J z B : ℝ) (hz : 1.2910400007 ≤ z)
    (hb : B ≤ 1.2910360718) (h : 3*z-2*B ≤ J) (hj : J ≤ 1.2914456525) :
    1.291047 < J ∧ J < 1.291446 := by
  constructor <;> linarith

theorem mass_bounds (J s : ℝ) (hl : 1.291047 ≤ J) (hu : J ≤ 1.291446)
    (hs : 0 ≤ s) (h : 2*J*s^2 = Real.pi^2) :
    1.95477 < s ∧ s < 1.95508 := by
  have pl := pow_le_pow_left₀ (by norm_num) Real.pi_gt_d6.le 2
  have pu := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d6.le 2
  constructor
  · by_contra! bad
    have e := pow_le_pow_left₀ hs bad 2
    linarith only [h, pl, e, mul_le_mul_of_nonneg_right hu (sq_nonneg s)]
  · by_contra! bad
    have e := pow_le_pow_left₀ (by norm_num) bad 2
    linarith only [h, pu, e, mul_le_mul_of_nonneg_right hl (sq_nonneg s)]

/-- The two cubed score inequalities have already absorbed the upper bounds on J and B. -/
theorem radius_bounds (z : ℝ)
    (outer : (1.2567140609 + z/25)^3 ≤ 1.291446 * 1.2914904798^2)
    (inner : (1.3252642869 - z/25)^3 ≤ 1.291446 * 1.2914738586^2) :
    0.8449 < z ∧ z < 0.8691 := by
  constructor
  · by_contra! bad
    have h : (1.3252642869 - 0.8449/25 : ℝ) ≤ 1.3252642869 - z/25 := by linarith
    have k := le_trans (pow_le_pow_left₀ (by norm_num) h 3) inner
    norm_num at k
  · by_contra! bad
    have h : (1.2567140609 + 0.8691/25 : ℝ) ≤ 1.2567140609 + z/25 := by linarith
    have k := le_trans (pow_le_pow_left₀ (by norm_num) h 3) outer
    norm_num at k

/-- Conditional on the spread test and its variance, with finite collision integral. -/
theorem collision (m B J v χ z : ℝ) (hm : 1.2945281048 ≤ m)
    (hb : B ≤ 1.2915527168) (hj : J ≤ 1.291446) (hv : 0 < v)
    (hu : v ≤ 0.0000208308) (h : 3*z-2*B ≤ J)
    (H : ∀ a b : ℝ, (a+b*(m-z))^2 ≤ χ*(a^2+b^2*v)) : 1.435 < χ := by
  have hgram := gram_one (m-z) v χ hv H
  have d : (0.00301096 : ℝ) ≤ m-z := by linarith
  have k := pow_le_pow_left₀ (by norm_num) d 2
  by_contra! bad
  linarith only [hgram, k, hu, mul_le_mul_of_nonneg_right bad hv.le]

/-- The final numerical implication assuming the companion displacement inequality. -/
theorem displacement (s χ D : ℝ) (hs : 1.95477 ≤ s) (hc : 1.435 ≤ χ)
    (hd : s^2 / 4 * χ ≤ D) : 1.370 < D := by
  have k := pow_le_pow_left₀ (by norm_num) hs 2
  linarith only [k, hd, mul_le_mul_of_nonneg_left hc (sq_nonneg s)]

end ProjectionBounds
