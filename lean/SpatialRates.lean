import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite inequalities for the spatial rates draft, Sections 2, 5 and 6.
The line inequality allows any finite labelling and any fractional assignment
of each ordered triple to its three coordinates. -/

namespace RandomGrid.SpatialRates
open Finset
noncomputable section

variable {ι : Type*} [Fintype ι]

structure Allocation (ι : Type*) where
  p : ι → ι → ι → ℝ
  q : ι → ι → ι → ℝ
  r : ι → ι → ι → ℝ
  hp : ∀ i j k, 0 ≤ p i j k
  hq : ∀ i j k, 0 ≤ q i j k
  hr : ∀ i j k, 0 ≤ r i j k
  total : ∀ i j k, p i j k + q i j k + r i j k = 1

def charge (A : Allocation ι) (c u : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k,
    (A.p i j k * (c i * u j * u k) +
     A.q i j k * (u i * c j * u k) +
     A.r i j k * (u i * u j * c k))

theorem charge_lower (A : Allocation ι) (c u t : ι → ℝ)
    (ht : ∀ i, 0 ≤ t i) (hc : ∀ i, t i ≤ c i) (hu : ∀ i, t i ≤ u i) :
    (∑ i, t i)^3 ≤ charge A c u := by
  have prod (i j k : ι) {a b d : ℝ} (ha : t i ≤ a) (hb : t j ≤ b) (hd : t k ≤ d) :
      t i * t j * t k ≤ a * b * d :=
    mul_le_mul (mul_le_mul ha hb (ht j) ((ht i).trans ha)) hd (ht k)
      (mul_nonneg ((ht i).trans ha) ((ht j).trans hb))
  have expand : (∑ i, t i)^3 = ∑ i, ∑ j, ∑ k, t i * t j * t k := by
    simp only [← mul_sum, ← sum_mul]
    ring
  rw [expand]
  unfold charge
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
  calc
    _ = (A.p i j k + A.q i j k + A.r i j k) * (t i * t j * t k) := by
      rw [A.total, one_mul]
    _ ≤ _ := by
      rw [add_mul, add_mul]
      exact add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (prod i j k (hc i) (hu j) (hu k)) (A.hp i j k))
        (mul_le_mul_of_nonneg_left (prod i j k (hu i) (hc j) (hu k)) (A.hq i j k)))
        (mul_le_mul_of_nonneg_left (prod i j k (hu i) (hu j) (hc k)) (A.hr i j k))

private theorem tangent {x u : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) :
    u^3 + 3 * u^2 * (x - u) ≤ x^3 := by
  nlinarith [mul_nonneg (sq_nonneg (x-u)) (show 0 ≤ x + 2*u by linarith)]


/-- The common excess can be removed from the first cube before tangency. -/
theorem scalar_bound {x y c u t e f z : ℝ}
    (ht : 0 ≤ t) (htc : t ≤ c) (hu : 0 ≤ u) (hcx : c ≤ x) (hy : 0 ≤ y)
    (he : u - (x - c + t) ≤ e) (hf : u - y ≤ f) (hz : t^3 ≤ z) :
    2*u^3 - z - 3*u^2*(e+f) ≤ x^3 + y^3 - c^3 := by
  have gain : (x - c + t)^3 ≤ x^3 - c^3 + t^3 := by
    have a : 0 ≤ x+t := by linarith
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hcx) (sub_nonneg.mpr htc)) a]
  have fac : 0 ≤ 3*u^2 := by positivity
  linarith [tangent (show 0 ≤ x-c+t by linarith) hu, tangent hy hu,
    mul_le_mul_of_nonneg_left he fac, mul_le_mul_of_nonneg_left hf fac]

def deficit (u x : ι → ℝ) : ℝ := ∑ i, max (u i - x i) 0

/-- A one-sided estimate improving the two-sided discrepancy in the first draft.
Only c ≤ x is required, and no upper bound is needed on the label masses. -/
theorem line_bound (A : Allocation ι) (x y c u : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hu : ∀ i, 0 ≤ u i)
    (hcx : ∀ i, c i ≤ x i) (hy : 0 ≤ ∑ i, y i) :
    2*(∑ i, u i)^3 - charge A c u - 3*(∑ i, u i)^2*(deficit u x + deficit u y)
      ≤ (∑ i, x i)^3 + (∑ i, y i)^3 - (∑ i, c i)^3 := by
  let t := fun i => min (c i) (u i)
  have ht (i) : 0 ≤ t i := le_min (hc i) (hu i)
  have htc (i) : t i ≤ c i := min_le_left _ _
  have htu (i) : t i ≤ u i := min_le_right _ _
  apply scalar_bound (sum_nonneg fun i _ => ht i) (sum_le_sum fun i _ => htc i)
    (sum_nonneg fun i _ => hu i) (sum_le_sum fun i _ => hcx i) hy
    _ _ (charge_lower A c u t ht htc htu)
  · rw [← sum_sub_distrib, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_le_sum fun i _ => ?_
    change u i - (x i - c i + min (c i) (u i)) ≤ max (u i - x i) 0
    rcases le_total (c i) (u i) with h|h
    · rw [min_eq_left h, sub_add_cancel]
      exact le_max_left _ _
    · rw [min_eq_right h]
      exact le_trans (by linarith [hcx i]) (le_max_right _ _)
  · rw [← sum_sub_distrib]
    exact sum_le_sum fun i _ => le_max_left _ _

/-- The coefficient 3 cannot be decreased even at one label,
with u=y=1 and no common mass. -/
theorem coefficient_sharp {C : ℝ}
    (h : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 2 - C*(1-x) ≤ x^3 + 1) :
    3 ≤ C := by
  by_contra! hC
  let d := min (1:ℝ) ((3-C)/6)
  have hd : 0 < d := lt_min zero_lt_one (by linarith)
  have h1 : d ≤ 1 := min_le_left _ _
  have h2 : d ≤ (3-C)/6 := min_le_right _ _
  have h3 : 0 < 3-C-3*d+d^2 := by nlinarith [sq_nonneg d]
  nlinarith [h (1-d) (by linarith) (by linarith), mul_pos hd h3]

/-- Any allocation on a finite hypergraph bounds the signed deficit.
An edge may charge only vertices where its test value is dominated by
the vertex test value. This holds for products of vertex tests in [0,1]. -/
theorem overload {E : Type*} [Fintype E] (w : E → ι → ℝ) (b q : ι → ℝ) (r : E → ℝ)
    (hw : ∀ e i, 0 ≤ w e i) (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, q i ≤ 1)
    (hr : ∀ e i, 0 < w e i → r e ≤ q i) :
    (∑ e, r e * ∑ i, w e i) - (∑ i, q i * b i) ≤
      ∑ i, max ((∑ e, w e i) - b i) 0 := by
  have ha : (∑ e, r e * ∑ i, w e i) ≤ ∑ i, q i * ∑ e, w e i := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_le_sum fun i _ => sum_le_sum fun e _ => ?_
    rcases (hw e i).eq_or_lt with h|h
    · rw [← h, mul_zero, mul_zero]
    exact mul_le_mul_of_nonneg_right (hr e i h) h.le
  refine le_trans (sub_le_sub ha (le_refl (∑ i, q i * b i))) ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sub]
  rcases le_total ((∑ e, w e i) - b i) 0 with h|h
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (hq i) h) (le_max_right _ _)
  exact le_trans (mul_le_of_le_one_left h (hq' i)) (le_max_left _ _)

/-- A finite, unnormalised version of the high-count argument in Section 6.
Probability weights may be zero. A hit bound for a larger family is allowed
because the hit of the restricted count is a subset of that event. -/
theorem many_witnesses (p W : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hw : ∀ i, 0 ≤ W i)
    {T B g : ℝ} (ht : 0 ≤ T) (hg : 0 ≤ g)
    (hit : (∑ i, if 0 < W i then p i else 0) ≤ B)
    (gap : g + T * B ≤ ∑ i, p i * W i) :
    g^2 ≤ (∑ i, if T ≤ W i then p i else 0) * (∑ i, p i * (W i)^2) := by
  let f := fun i => if T ≤ W i then Real.sqrt (p i) else 0
  let h := fun i => Real.sqrt (p i) * W i
  have bound : (∑ i, p i * W i) ≤
      (∑ i, f i * h i) + T * (∑ i, if 0 < W i then p i else 0) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    by_cases a : T ≤ W i
    · have heq : f i * h i = p i * W i := by
        simp only [f, h, if_pos a, ← mul_assoc, Real.mul_self_sqrt (hp i)]
      rw [heq]
      exact le_add_of_nonneg_right (mul_nonneg ht (by split <;> simp [hp i]))
    simp only [f, if_neg a, zero_mul, zero_add]
    rcases (hw i).eq_or_lt with b|b
    · simp [← b]
    rw [if_pos b, mul_comm]
    exact mul_le_mul_of_nonneg_right (not_le.mp a).le (hp i)
  have low : g ≤ ∑ i, f i * h i := by
    linarith [mul_le_mul_of_nonneg_left hit ht]
  have h1 (i : ι) : (f i)^2 = if T ≤ W i then p i else 0 := by
    unfold f
    split <;> simp [Real.sq_sqrt (hp i)]
  have h2 (i : ι) : (h i)^2 = p i * (W i)^2 := by
    rw [show h i = Real.sqrt (p i) * W i from rfl, mul_pow, Real.sq_sqrt (hp i)]
  have cs := sum_mul_sq_le_sq_mul_sq univ f h
  simp only [h1, h2] at cs
  exact (pow_le_pow_left₀ hg low 2).trans cs

end
end RandomGrid.SpatialRates
