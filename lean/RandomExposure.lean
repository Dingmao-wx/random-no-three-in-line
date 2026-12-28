import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite steps in the random exposure argument of Grid Section 25. -/
namespace RandomExposure
open Finset
noncomputable section
variable {ι : Type*} [Fintype ι]

theorem mix_floor {z : ℝ} (hz : 0 ≤ z) : 1/2 ≤ (1+z)/2 := by linarith

theorem exposure_weight {p t : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/64)
    (ht : t ≤ 1) :
    0 < 1-t*p ∧ p/(1-t*p) ≤ 2*p ∧ p/(1-t*p)*(1-t*p) = p := by
  have h : 1/2 ≤ 1-t*p := by nlinarith
  have hd : 0 < 1-t*p := by linarith
  refine ⟨hd, (div_le_iff₀ hd).mpr ?_, div_mul_cancel₀ _ hd.ne'⟩
  nlinarith

/-- The squared posterior increment equals the gain in second moment. -/
theorem posterior_gain (w f : ι → ℝ) (r : ℝ)
    (unit : ∑ i, w i = 1) (mean : ∑ i, w i * f i = r) :
    ∑ i, w i * (f i - r)^2 = (∑ i, w i * (f i)^2) - r^2 := by
  calc
    _ = ∑ i, (w i * (f i)^2 - w i*f i*(2*r) + w i*r^2) :=
      sum_congr rfl fun i _ => by ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, unit, mean]
      ring

/-- Conditional pair density after subtracting the product of its marginals. -/
theorem pair_difference {m : ℝ} (hm : 0 < m) (x y z : ℝ) :
    (m+x+y+z)/m - ((m+x)/m)*((m+y)/m) = z/m-x*y/m^2 := by
  field_simp
  ring

theorem reference_norm (w h z : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hz : ∀ i, 1/2 ≤ z i) :
    ∑ i, w i*(h i)^2 ≤ 2*∑ i, w i*z i*(h i)^2 := by
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  linarith only [mul_le_mul_of_nonneg_right (hz i) (mul_nonneg (hw i) (sq_nonneg (h i)))]

theorem diagonal (q a : ι → ℝ) {p : ℝ} (hq : ∀ i, 0 ≤ q i)
    (ha : ∀ i, 0 ≤ a i) (cap : ∀ i, q i ≤ 2*p) :
    ∑ i, (q i)^2*a i ≤ 2*p*(∑ i, q i*a i) := by
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  linarith only [mul_le_mul_of_nonneg_right (cap i) (mul_nonneg (hq i) (ha i))]

theorem offdiag {m A h k W : ℝ} (hm : 0 < m) (hh : 0 ≤ h) (hk : 0 ≤ k)
    (cap : W ≤ 2*m*A) :
    (k/m+h/m^2)*W ≤ 2*A*(k+h/m) := by
  refine (mul_le_mul_of_nonneg_left cap (by positivity : 0 ≤ k/m+h/m^2)).trans ?_
  apply le_of_eq
  field_simp
  ring

/-- Includes the zero-gain case. k represents the square root of H2. -/
theorem gain_charge {m A h k v p S : ℝ} (hm : 0 < m) (ha : 0 ≤ A)
    (hh : 0 ≤ h) (hk : 0 ≤ k) (hp : 0 ≤ p) (hv : 0 ≤ v) (hu : v ≤ 1/4)
    (cs : A^2 ≤ v*S) (energy : S ≤ 2*p*A+2*A*(k+h/m)) :
    m*A ≤ 2*p*(m*v)+2*(m*v)*k+h/2 := by
  rcases ha.eq_or_lt with ha|ha
  · subst A
    rw [mul_zero]
    positivity
  have h1 : A ≤ v*(2*p+2*(k+h/m)) := by
    apply le_of_mul_le_mul_right _ ha
    linarith only [cs, mul_le_mul_of_nonneg_left energy hv]
  have h2 : m*A ≤ m*(v*(2*p+2*(k+h/m))) := mul_le_mul_of_nonneg_left h1 hm.le
  rw [show m*(v*(2*p+2*(k+h/m))) = 2*p*(m*v)+2*(m*v)*k+2*v*h by field_simp; ring] at h2
  linarith only [h2, mul_le_mul_of_nonneg_right hu hh]

theorem mixed_square {m r : ℝ} (hm : 0 ≤ m) (hr : 0 ≤ r) (hu : r ≤ 1) :
    (m*(r*(1-r)))^2 ≤ 2*(m*r)+2*(m-1)^2 := by
  have h1 : 0 ≤ m*(r*(1-r)) := by
    exact mul_nonneg hm (mul_nonneg hr (sub_nonneg.mpr hu))
  have h2 : m*(r*(1-r)) ≤ m*r := by
    linarith only [mul_nonneg hm (sq_nonneg r)]
  have h3 := pow_le_pow_left₀ h1 h2 2
  have h4 : (m*r)^2 ≤ 2*(m*r)+2*(m-1)^2 := by
    rcases le_total (m*r) 1 with h|h
    · nlinarith only [mul_nonneg hm hr, h, sq_nonneg (m-1)]
    · have h5 : m*r ≤ m := mul_le_of_le_one_right hm hu
      nlinarith only [h, h5, sq_nonneg (m*r-2)]
  exact h3.trans h4
/-- Young's inequality for transferring the predictor frequency. -/
theorem predictor_shift {d u z : ℝ} (hd : 0 ≤ d) (hu : 0 ≤ u) (hz : z^2 ≤ d*u) :
    z ≤ u/8 + 2*d := by
  by_contra! h
  have hh := pow_lt_pow_left₀ h (by positivity : 0 ≤ u/8+2*d) (by norm_num : (2 : ℕ) ≠ 0)
  linarith only [hh, hz, sq_nonneg (u-16*d)]

theorem predictor_mean {s d u z : ℝ} (hs : 0 < s) (hd : d ≤ s/65536)
    (hu : u ≤ 65*s/64+z) (hy : z ≤ u/8+2*d) :
    u ≤ 5*s/4 := by linarith

theorem posterior_lower {s a u F : ℝ} (hs : 0 < s) (ha : 63*s/128 ≤ a)
    (hu : u ≤ 5*s/4) (hf : 0 ≤ F) (cs : a^2 ≤ F*u) :
    s/6 < F := by
  have h0 := pow_le_pow_left₀ (by positivity : 0 ≤ 63*s/128) ha 2
  apply lt_of_mul_lt_mul_right _ hs.le
  nlinarith only [h0, cs, mul_le_mul_of_nonneg_left hu hf, pow_pos hs 2]

theorem terminal_piece {J θ : ℝ} (hj : 0 ≤ J) (ht : 0 ≤ θ) :
    (1/(64*(1+J)))*(J*θ) ≤ θ/64 := by
  have h : (0 : ℝ) < 64*(1+J) := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ h]
  linarith

/-- The square root term in (25.6) with D(1) = d/4. -/
theorem root_term {s d L z : ℝ} (hs : 0 < s) (hd : 0 ≤ d)
    (hl : 1 ≤ L) (small : d*L < s/65536)
    (hz : z^2 ≤ 8*(s/2+d/4)*(d/4)*L) :
    z < s/128 := by
  have hd1 : d ≤ s/65536 := by nlinarith
  have h : z^2 ≤ 2*(s/2+d/4)*(d*L) := by linarith
  have h1 : 2*(s/2+d/4)*(d*L) ≤ 2*s*(d*L) :=
    mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hd (by linarith))
  by_contra! hbad
  have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ s/128) hbad 2
  linarith only [h, h1, h2, mul_lt_mul_of_pos_left small hs, pow_pos hs 2]

theorem posterior_upper {s d p z F : ℝ} (hs : 0 < s) (hs' : s ≤ 1/2)
    (hp : p ≤ 1/64) (hd : d ≤ s/65536) (hz : z < s/128)
    (bound : F ≤ (s/2)^2+(2*p+1/64)*(s/2)+z+d/8) :
    F < s/6 := by
  linarith only [hs, mul_le_mul_of_nonneg_right hs' hs.le,
    mul_le_mul_of_nonneg_right hp hs.le, hd, hz, bound]

/-- Numerical implication of the integrated differential estimate and the
posterior Cauchy-Schwarz lower bound. -/
theorem prediction_cost {s d L p z F a u q r : ℝ}
    (hs : 0 < s) (hs' : s ≤ 1/2) (hd : 0 ≤ d) (hl : 1 ≤ L)
    (hp : p ≤ 1/64) (hf : 0 ≤ F) (ha : 63*s/128 ≤ a)
    (hu : 0 ≤ u) (hq : q ≤ 65*s/64) (transfer : u ≤ q+r)
    (cs₁ : r^2 ≤ d*u) (cs₂ : a^2 ≤ F*((q+u)/2))
    (root : z^2 ≤ 8*(s/2+d/4)*(d/4)*L)
    (bound : F ≤ (s/2)^2+(2*p+1/64)*(s/2)+z+d/8) :
    s/65536 ≤ d*L := by
  by_contra! small
  have hd1 : d ≤ s/65536 := by nlinarith
  have upper := posterior_upper hs hs' hp hd1 (root_term hs hd hl small root) bound
  have hu1 := predictor_mean hs hd1 (by linarith : u ≤ 65*s/64+r)
    (predictor_shift hd hu cs₁)
  exact (not_lt_of_ge upper.le) (posterior_lower hs ha (by linarith) hf cs₂)

end
end RandomExposure
