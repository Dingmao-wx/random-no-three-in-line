import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A separation criterion for binary experiments, and finite identities used
in the proof of the conditional second moment theorem. -/
noncomputable section
namespace IsolateExperiments
open Finset MeasureTheory Set Real

def filterPoly (d x : ℝ) : ℝ :=
  x*(x-1)^2*((1-x-d)^2-d^2/300)

def five (d : ℝ) (h : ℕ → ℝ) : ℝ :=
  let b := (1-d)^2 - d^2/300
  let c := -2*(1-d)
  b*h 1 + (c-2*b)*h 2 + (1-2*c+b)*h 3 + (c-2)*h 4 + h 5

/-- Five log affinities of a Poisson experiment at j/6 with x the sixth
root of the ratio. The two extra terms allow any affine function of the index. -/
theorem five_polynomial (d a b x : ℝ) :
    five d (fun j => x^j + a + b*j) =
    filterPoly d x := by
  unfold five filterPoly
  norm_num
  ring

theorem forbidden_zero (d : ℝ) : filterPoly d 0 = 0 := by
  simp [filterPoly]

theorem positive_ratio (d x : ℝ) (hd : 0 ≤ d) (hx : 1 ≤ x) :
    0 ≤ filterPoly d x := by
  have hu : 0 ≤ (1-x-d)^2-d^2/300 := by
    nlinarith [sq_nonneg (x-1), mul_nonneg (sub_nonneg.mpr hx) hd, sq_nonneg d]
  unfold filterPoly
  have hx' : 0 ≤ x := by linarith
  positivity

theorem negative_target (d q : ℝ) (hd : 0 < d) (hu : d < 1) (hq : 0 < q) :
    q*filterPoly d (1-d) = -q*(1-d)*d^4/300 ∧ q*filterPoly d (1-d) < 0 := by
  have e : q*filterPoly d (1-d) = -q*(1-d)*d^4/300 := by
    unfold filterPoly
    ring
  refine ⟨e, ?_⟩
  rw [e]
  have h : 0 < q*(1-d)*d^4/300 := by
    have : 0 < 1-d := by linarith
    positivity
  linarith

def z (t : ℝ) : ℝ := 1 - Real.exp (-t/6)

theorem quarter (t : ℝ) (ht : 0 < t) :
    0 ≤ z t ∧ z t ≤ 4*z (t/4) ∧ (z t ≤ 5/16 → 3*z (t/4) ≤ z t) := by
  let x := Real.exp (-(t/4)/6)
  have hx : 0 < x := Real.exp_pos _
  have hx' : x ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h : z t = 1-x^4 := by
    unfold z x
    rw [← Real.exp_nat_mul]
    norm_num
    ring_nf
  have e : z (t/4) = 1-x := rfl
  have h2 : x^2 ≤ x := by nlinarith
  have h3 : x^3 ≤ x^2 := by nlinarith [mul_le_mul_of_nonneg_right hx' (sq_nonneg x)]
  have h4 : x^4 ≤ x^3 := by nlinarith [mul_le_mul_of_nonneg_right hx' (pow_nonneg hx.le 3)]
  have eq : 1-x^4 = (1-x)*(1+x+x^2+x^3) := by ring
  rw [h, e]
  refine ⟨by linarith, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left (show 1+x+x^2+x^3 ≤ 4 by linarith)
      (sub_nonneg.mpr hx')]
  · intro hsmall
    nlinarith [mul_le_mul_of_nonneg_left (show 3 ≤ 1+x+x^2+x^3 by linarith)
      (sub_nonneg.mpr hx')]


/-- Any nonnegative density with at least one quarter of its value at t/4
satisfies a pointwise lower bound at one of the two scales. -/
theorem two_scales (d t w v : ℝ) (hd : 0 < d) (hd' : d ≤ 1/4) (ht : 0 < t)
    (hw : 0 ≤ w) (hv : w ≤ 4*v) :
    d^2*w ≤ 16*(w*(z t-d)^2) + 16*(v*(z (t/4)-d)^2) := by
  have hn : 0 ≤ v := by linarith
  have hl := mul_nonneg hw (sq_nonneg (z t-d))
  have hr := mul_nonneg hn (sq_nonneg (z (t/4)-d))
  by_cases h : d^2 ≤ 16*(z t-d)^2
  · nlinarith [mul_le_mul_of_nonneg_right h hw]
  · have h1 : z t ≤ 5*d/4 := by
      by_contra! hlt
      nlinarith [mul_pos (show 0 < z t-5*d/4 by linarith)
        (show 0 < z t-3*d/4 by linarith)]
    have h2 := (quarter t ht).2.2 (by linarith)
    have h3 : d^2 ≤ 4*(z (t/4)-d)^2 := by
      nlinarith [mul_nonneg (show 0 ≤ d/2-z (t/4) by linarith)
        (show 0 ≤ 3*d/2-z (t/4) by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right h3 hn,
      mul_le_mul_of_nonneg_right hv (sq_nonneg d)]


def density (u t : ℝ) : ℝ :=
  (exp (-t/6)*exp (-t/u)) * (z t)^2 / (2*t)

theorem density_bounds (u t : ℝ) (hu : 0 < u) (ht : 0 < t) :
    0 ≤ density u t ∧ density u t ≤ exp (-t/6) ∧
    density u t ≤ 4*density u (t/4) := by
  have h := quarter t ht
  have hz := h.1
  have h2 : z t ≤ 1 := sub_le_self _ (exp_pos _).le
  have he : exp (-t/u) ≤ 1 := exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (by linarith) hu.le)
  have ha : z t ≤ t/6 := by
    unfold z
    linarith [Real.add_one_le_exp (-t/6)]
  have hb : z t ^ 2 ≤ 2*t := by nlinarith
  have hd : exp (-t/6)*exp (-t/u) ≤ exp (-(t/4)/6)*exp (-(t/4)/u) :=
    mul_le_mul (exp_le_exp.mpr (by linarith))
      (exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hu.le))
      (exp_pos _).le (exp_pos _).le
  have hq : z t ^ 2 ≤ 16*z (t/4)^2 := by nlinarith [h.2.1]
  unfold density
  refine ⟨by positivity, (div_le_iff₀ (by positivity : 0 < 2*t)).mpr ?_, ?_⟩
  · exact mul_le_mul (mul_le_of_le_one_right (exp_pos _).le he) hb
      (sq_nonneg _) (exp_pos _).le
  · have hm := mul_le_mul hd hq (sq_nonneg _) (by positivity)
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity : 0 < 2*t) (by positivity : 0 < 2*(t/4))).mpr
    linarith only [mul_le_mul_of_nonneg_right hm ht.le]


/-- A quantitative bound stronger than the 1/300 needed by the
five-affinity functional, on the positive half-line. -/
theorem integral_guard (d : ℝ) (hd : 0 < d) (hd' : d ≤ 1/4)
    (W : ℝ → ℝ) (hW : IntegrableOn W (Ioi 0))
    (hpos : ∀ t : ℝ, 0 < t → 0 ≤ W t)
    (hscale : ∀ t : ℝ, 0 < t → W t ≤ 4 * W (t/4))
    (hG : IntegrableOn (fun t => W t*(z t-d)^2) (Ioi 0)) :
    d^2 * (∫ t in Ioi (0:ℝ), W t) ≤
      80 * ∫ t in Ioi (0:ℝ), W t*(z t-d)^2 := by
  let G := fun t : ℝ => W t*(z t-d)^2
  have hc : (0:ℝ) < 1/4 := by norm_num
  have hk : IntegrableOn (fun t => G (1/4*t)) (Ioi (0:ℝ)) := by
    rw [integrableOn_Ioi_comp_mul_left_iff G 0 hc, mul_zero]
    exact hG
  have hi : IntegrableOn G (Ioi (0:ℝ)) := hG
  have hh := setIntegral_mono_on (hW.const_mul (d^2))
    ((hi.const_mul 16).add (hk.const_mul 16)) measurableSet_Ioi
    (by
      intro t ht
      change d^2 * W t ≤ 16 * G t + 16 * G (1/4*t)
      rw [show 1/4*t = t/4 by ring]
      exact two_scales d t _ _ hd hd' ht (hpos t ht) (hscale t ht))
  change (∫ t in Ioi (0:ℝ), d^2 * W t) ≤
    ∫ t in Ioi (0:ℝ), 16 * G t + 16 * G (1/4*t) at hh
  rw [integral_add (hi.const_mul 16) (hk.const_mul 16),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_comp_mul_left_Ioi G 0 hc, mul_zero, smul_eq_mul] at hh
  change d^2 * (∫ t in Ioi (0:ℝ), W t) ≤ 80 * ∫ t in Ioi (0:ℝ), G t
  linarith

/-- Conditional second moment identity for arbitrary finite reports.
p is the mass of a report, a is the probability of the conditioning event
given that report and b is the marginal probability of the event. -/
theorem replica {ι : Type*} (s : Finset ι) (p a : ι → ℝ) (b : ℝ) :
    (∑ i ∈ s, p i * (a i / b)^2) = (∑ i ∈ s, p i * (a i * a i))/b^2 := by
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [div_pow]
  ring


theorem variance_sign (d u : ℝ) (hd : 0 < d) (hd' : d ≤ 1/4) (hu : 0 < u) :
    0 ≤ ∫ t in Ioi (0:ℝ), density u t * ((z t-d)^2 - d^2/300) := by
  have hi := integrableOn_exp_mul_Ioi (show (-1/6:ℝ) < 0 by norm_num) 0
  have hw : IntegrableOn (density u) (Ioi (0:ℝ)) := by
    apply Integrable.mono' hi
    · unfold density z
      exact (by fun_prop : Measurable (fun t => (exp (-t/6)*exp (-t/u)) *
        (1 - exp (-t/6))^2 / (2*t))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      obtain ⟨hn, h, _⟩ := density_bounds u t hu ht
      rw [Real.norm_eq_abs, abs_of_nonneg hn]
      convert h using 2
      ring_nf
  have hg : IntegrableOn (fun t => density u t*(z t-d)^2) (Ioi (0:ℝ)) := by
    apply Integrable.mono' hw
    · unfold density z
      apply Measurable.aestronglyMeasurable
      fun_prop
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have h := (density_bounds u t hu ht).1
      have hz := (quarter t ht).1
      have hz' : z t ≤ 1 := sub_le_self _ (exp_pos _).le
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h (sq_nonneg _))]
      have ha : 0 ≤ 1-(z t-d) := by linarith
      have hb : 0 ≤ 1+(z t-d) := by linarith
      exact mul_le_of_le_one_right h (by nlinarith [mul_nonneg ha hb])
  have h := integral_guard d hd hd' (density u) hw
    (fun t ht => (density_bounds u t hu ht).1)
    (fun t ht => (density_bounds u t hu ht).2.2) hg
  have hnonneg : 0 ≤ ∫ t in Ioi (0:ℝ), density u t*(z t-d)^2 := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (density_bounds u t hu ht).1 (sq_nonneg _)
  simp_rw [mul_sub]
  rw [integral_sub hg (hw.mul_const _), integral_mul_const]
  linarith


theorem poisson_filter (d q x : ℝ) :
    five d (fun j => q * (x^j - 1 - (j:ℝ)/6 * (x^6-1))) = q*filterPoly d x := by
  unfold five filterPoly
  norm_num
  ring

theorem gaussian_filter (d a : ℝ) :
    five d (fun j => -a*(j:ℝ)/6*(1-(j:ℝ)/6)) = a/18*(d^2-d^2/300) := by
  unfold five
  norm_num
  ring

end IsolateExperiments
