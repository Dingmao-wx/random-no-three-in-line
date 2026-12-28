import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Section 10 of One fractional packing for weighted hypergraph counts.
The exponent s is q - 1. All measures below are finite arrays. -/
namespace SamplingLaw
open Finset
noncomputable section
variable {ι σ Ω : Type*} [Fintype ι] [Fintype σ] [Fintype Ω]

theorem power_step {x s : ℝ} (hx : 0 ≤ x) (hs : 0 < s) :
    x ^ (s+1) = x * x ^ s := by
  rw [Real.rpow_add_of_nonneg hx hs.le zero_le_one, Real.rpow_one, mul_comm]

/-- Tangent inequality in a form which also works at v = 0. -/
theorem tangent {z v s : ℝ} (hz : 0 ≤ z) (hv : 0 ≤ v) (hs : 0 < s) :
    (s+1)*z*v^s ≤ z^(s+1) + s*v*v^s := by
  rcases hv.eq_or_lt with h | h
  · subst v
    rw [Real.zero_rpow hs.ne']
    simpa using Real.rpow_nonneg hz (s+1)
  have hh := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ z/v-1 by linarith [div_nonneg hz hv]) (show 1 ≤ s+1 by linarith)
  rw [show 1+(z/v-1) = z/v by ring, Real.div_rpow hz hv, le_div_iff₀ (Real.rpow_pos_of_pos h _)] at hh
  rw [power_step hv hs] at hh
  have he : (1+(s+1)*(z/v-1))*(v*v^s) = (s+1)*z*v^s - s*v*v^s := by
    field_simp
    ring
  rw [he] at hh
  linarith

/-- Common price retained between two samples, conditional on the first. -/
theorem retained (p u v : Ω → ℝ) {s a δ : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hu : ∀ i, 0 ≤ u i) (ha : 0 ≤ a)
    (hs : 0 < s) (hs1 : s ≤ 1) (ub : ∀ i, u i ≤ a)
    (uv : ∀ i, u i ≤ v i) (avg : δ*a ≤ ∑ i, p i*u i) :
    δ*a^s ≤ ∑ i, p i*v i^s := by
  rcases ha.eq_or_lt with h | h
  · subst a
    rw [Real.zero_rpow hs.ne', mul_zero]
    exact sum_nonneg fun i _ => mul_nonneg (hp i)
      (Real.rpow_nonneg ((hu i).trans (uv i)) _)
  apply le_of_mul_le_mul_right _ h
  calc
    _ = (δ*a)*a^s := by ring
    _ ≤ (∑ i, p i*u i)*a^s :=
      mul_le_mul_of_nonneg_right avg (Real.rpow_nonneg ha s)
    _ ≤ _ := by
      rw [sum_mul, sum_mul]
      refine sum_le_sum fun i _ => ?_
      have ht := Real.rpow_le_rpow_of_exponent_ge' (div_nonneg (hu i) ha)
        ((div_le_one h).mpr (ub i)) hs.le hs1
      rw [Real.rpow_one, Real.div_rpow (hu i) ha] at ht
      have hq := (div_le_div_iff₀ h (Real.rpow_pos_of_pos h s)).mp ht
      have hm := mul_le_mul_of_nonneg_left
        (hq.trans (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (hu i) (uv i) hs.le) ha)) (hp i)
      linarith only [hm]

/-- Couple the two mixtures by their nonnegative incidence masses. -/
theorem exchange (w : ι → σ → ℝ) (a f : ι → ℝ) (b g : σ → ℝ)
    {δ : ℝ} (hw : ∀ i j, 0 ≤ w i j)
    (row : ∀ i, ∑ j, w i j = a i) (col : ∀ j, ∑ i, w i j = b j)
    (dom : ∀ i j, 0 < w i j → δ*g j ≤ f i) :
    δ*(∑ j, b j*g j) ≤ ∑ i, a i*f i := by
  calc
    _ = ∑ j, ∑ i, w i j*(δ*g j) := by
      simp_rw [← sum_mul, col, mul_sum]
      exact sum_congr rfl fun j _ => by ring
    _ ≤ ∑ j, ∑ i, w i j*f i := by
      refine sum_le_sum fun j _ => sum_le_sum fun i _ => ?_
      rcases (hw i j).eq_or_lt with h | h
      · simp [← h]
      · exact mul_le_mul_of_nonneg_left (dom i j h) (hw i j)
    _ = _ := by rw [sum_comm]; simp_rw [← sum_mul, row]

/-- Mixture of the conditional laws at the test V^s. -/
theorem mixture (a : ι → ℝ) (f : ι → Ω → ℝ) (p Z V : Ω → ℝ) (s : ℝ)
    (hz : ∀ o, ∑ i, a i * f i o = p o * Z o) :
    ∑ i, a i * (∑ o, f i o * V o ^ s) = ∑ o, p o * Z o * V o ^ s := by
  simp_rw [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul, hz]

/-- The expected score power is bounded by the mixed moment on the edge law. -/
theorem edge_bound (a D : ι → ℝ) (f : ι → Ω → ℝ) (V : Ω → ℝ)
    {s : ℝ} (hs : 0 < s) (ha : ∀ i, 0 ≤ a i) (hd : ∀ i, 0 ≤ D i)
    (hf : ∀ i o, 0 ≤ f i o) (unit : ∀ i, ∑ o, f i o = 1)
    (support : ∀ i o, 0 < f i o → D i ≤ V o) :
    ∑ i, a i * D i ^ s ≤ ∑ i, a i * (∑ o, f i o * V o ^ s) := by
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (ha i)
  calc
    _ = ∑ o, f i o * D i ^ s := by rw [← sum_mul, unit, one_mul]
    _ ≤ _ := by
      refine sum_le_sum fun o _ => ?_
      rcases (hf i o).eq_or_lt with h | h
      · simp [← h]
      · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hd i) (support i o h) hs.le) h.le

/-- The tangent at δ V avoids dividing by a possibly zero mixed moment. -/
theorem absorb (p Z V : Ω → ℝ) {δ s : ℝ} (hd : 0 ≤ δ) (hs : 0 < s)
    (hp : ∀ o, 0 ≤ p o) (hz : ∀ o, 0 ≤ Z o) (hv : ∀ o, 0 ≤ V o)
    (mix : δ*(∑ o, p o*V o*V o^s) ≤ ∑ o, p o*Z o*V o^s) :
    δ^s * (∑ o, p o*Z o*V o^s) ≤ ∑ o, p o*Z o^(s+1) := by
  have h : (s+1)*δ^s*(∑ o, p o*Z o*V o^s) ≤
      (∑ o, p o*Z o^(s+1)) + s*δ^s*(δ*(∑ o, p o*V o*V o^s)) := by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun o _ => ?_
    have ht := mul_le_mul_of_nonneg_left (tangent (hz o) (mul_nonneg hd (hv o)) hs) (hp o)
    rw [Real.mul_rpow hd (hv o)] at ht
    linarith only [ht]
  have hgain := mul_le_mul_of_nonneg_left mix (mul_nonneg hs.le (Real.rpow_nonneg hd s))
  linarith only [h, hgain]

/-- Equation (10.2) in multiplied form. The test comparison dom is on
conditional samples, not on the unconditional outcome distribution.
The edge and row conditional masses are f and g respectively. -/
theorem same_order (a D : ι → ℝ) (b : σ → ℝ) (w : ι → σ → ℝ)
    (f : ι → Ω → ℝ) (g : σ → Ω → ℝ) (p Z V : Ω → ℝ)
    {δ s : ℝ} (hδ : 0 ≤ δ) (hs : 0 < s)
    (hp : ∀ o, 0 ≤ p o) (hz : ∀ o, 0 ≤ Z o) (hv : ∀ o, 0 ≤ V o)
    (ha : ∀ i, 0 ≤ a i) (hd : ∀ i, 0 ≤ D i)
    (hf : ∀ i o, 0 ≤ f i o) (unit : ∀ i, ∑ o, f i o = 1)
    (support : ∀ i o, 0 < f i o → D i ≤ V o)
    (hw : ∀ i j, 0 ≤ w i j) (row : ∀ i, ∑ j, w i j = a i)
    (col : ∀ j, ∑ i, w i j = b j)
    (zlaw : ∀ o, ∑ i, a i * f i o = p o * Z o)
    (vlaw : ∀ o, ∑ j, b j * g j o = p o * V o)
    (dom : ∀ i j, 0 < w i j → δ*(∑ o, g j o*V o^s) ≤ ∑ o, f i o*V o^s) :
    δ^s * (∑ i, a i * D i ^ s) ≤ ∑ o, p o * Z o ^ (s+1) := by
  have h := exchange w a (fun i => ∑ o, f i o * V o ^ s) b
    (fun j => ∑ o, g j o * V o ^ s) hw row col dom
  rw [mixture b g p V V s vlaw, mixture a f p Z V s zlaw] at h
  have e := edge_bound a D f V hs ha hd hf unit support
  rw [mixture a f p Z V s zlaw] at e
  exact (mul_le_mul_of_nonneg_left e (Real.rpow_nonneg hδ _)).trans
    (absorb p Z V hδ hs hp hz hv h)


/-- Turn conditional price retention into the comparison used in same_order.
K is the transition from a row-conditioned to an edge-conditioned sample. -/
theorem transition (f g V : Ω → ℝ) (K U : Ω → Ω → ℝ)
    {δ s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hg : ∀ i, 0 ≤ g i) (hv : ∀ i, 0 ≤ V i)
    (hk : ∀ i j, 0 ≤ K i j) (hu : ∀ i j, 0 ≤ U i j)
    (left : ∀ i j, U i j ≤ V i) (right : ∀ i j, U i j ≤ V j)
    (out : ∀ j, ∑ i, g i * K i j = f j)
    (survive : ∀ i, 0 < g i → δ*V i ≤ ∑ j, K i j * U i j) :
    δ*(∑ i, g i * V i^s) ≤ ∑ j, f j * V j^s := by
  calc
    _ ≤ ∑ i, g i * ∑ j, K i j * V j^s := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      rcases (hg i).eq_or_lt with h | h
      · simp [← h]
      · rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left
          (retained (K i) (U i) V (hk i) (hu i) (hv i) hs hs1
            (left i) (right i) (survive i h)) h.le
    _ = _ := by
      simp_rw [mul_sum, ← mul_assoc]
      rw [sum_comm]
      simp_rw [← sum_mul, out]

/-- The gap at order two pays for squared prediction error. -/
theorem square_gap (p Z V : Ω → ℝ) {M : ℝ}
    (h : M ≤ ∑ i, p i * Z i * V i)
    (h' : ∑ i, p i * V i * V i ≤ ∑ i, p i * Z i * V i) :
    (∑ i, p i * (Z i - V i)^2) ≤ (∑ i, p i * Z i^2) - M := by
  have e : (∑ i, p i * (Z i - V i)^2) =
      (∑ i, p i * Z i^2) - 2*(∑ i, p i * Z i * V i) +
      ∑ i, p i * V i * V i := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  linarith only [e,h,h']

/-- Load of a tight row after prescribing additional minus signs. -/
theorem signed_row {a p n : ℝ} (ha : 0 ≤ a) (hn : 0 < n)
    (h : p ≤ 1/(n+1)) (x : ℝ) (j : ℕ) :
    (n+1-j)*((1-x)*a/(n+1) + x*a/(n+1)) ≤ a*(1-p)^j := by
  have hn' : 0 < n+1 := by linarith
  have hp' : p ≤ 1 := h.trans ((div_le_one hn').mpr (by linarith))
  have hb : 1 + (j : ℝ)*(-p) ≤ (1-p)^j := by
    rcases j with _ | j
    · simp
    · have he := one_add_mul_self_le_rpow_one_add (show -1 ≤ -p by linarith)
        (show 1 ≤ ((j+1 : ℕ) : ℝ) by simp)
      rw [Real.rpow_natCast, ← sub_eq_add_neg] at he
      exact he
  have hmul := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg j)
  calc
    _ = a*(1-j*(1/(n+1))) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hmul,hb]) ha

/-- Merging full word choices preserves each row capacity by averaging. -/
theorem split_row (load cap fraction : ι → ℝ)
    (h : ∀ i, load i ≤ cap i) (hf : ∀ i, 0 ≤ fraction i) :
    ∑ i, load i * fraction i ≤ ∑ i, cap i * fraction i :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (hf i)

/-- A parameter interval used by the order-two example. -/
theorem explicit_gap {L : ℝ} (hl : 9/10 < L) (hu : L ≤ 1) :
    1 + (1 + (1025/1024 : ℝ)/8192*33^2)/(L*(7/8)^2) < 3 ∧
    4 < (1 + 1023/257 : ℝ)/L := by
  have h : 0 < L := by linarith
  constructor
  · suffices (1 + (1025/1024 : ℝ)/8192*33^2)/(L*(7/8)^2) < 2 by linarith
    rw [div_lt_iff₀ (by positivity)]
    linarith
  · rw [lt_div_iff₀ h]
    linarith

/-- Sum the individual survival inequalities with the original prices. -/
theorem common_price (y : σ → ℝ) (old : σ → ℝ) (both : Ω → σ → ℝ) (p : Ω → ℝ)
    {δ : ℝ} (hy : ∀ j, 0 ≤ y j)
    (survive : ∀ j, 0 < y j → δ*old j ≤ ∑ o, p o * both o j) :
    δ*(∑ j, y j * old j) ≤ ∑ o, p o * ∑ j, y j * both o j := by
  rw [mul_sum]
  simp_rw [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  rcases (hy j).eq_or_lt with h | h
  · simp [← h]
  · rw [mul_left_comm]
    refine (mul_le_mul_of_nonneg_left (survive j h) h.le).trans_eq ?_
    rw [mul_sum]
    exact sum_congr rfl fun o _ => by ring

/-- When the coupled samples are nested, all positive powers work.
K is the conditional kernel after the sample containing a priced row. -/
theorem nested (f g V : Ω → ℝ) (K : Ω → Ω → ℝ)
    {s : ℝ} (hs : 0 < s) (hg : ∀ i, 0 ≤ g i) (hv : ∀ i, 0 ≤ V i)
    (hk : ∀ i j, 0 ≤ K i j) (unit : ∀ i, ∑ j, K i j = 1)
    (out : ∀ j, ∑ i, g i * K i j = f j)
    (mono : ∀ i j, 0 < g i * K i j → V i ≤ V j) :
    (1:ℝ)*(∑ i, g i * V i^s) ≤ ∑ j, f j * V j^s := by
  refine exchange (fun j i => g i * K i j) f (fun j => V j^s) g
    (fun i => V i^s) (fun j i => mul_nonneg (hg i) (hk i j)) out ?_ ?_
  · intro i
    rw [← mul_sum, unit, mul_one]
  · intro j i h
    rw [one_mul]
    exact Real.rpow_le_rpow (hv i) (mono i j h) hs.le

end
end SamplingLaw
