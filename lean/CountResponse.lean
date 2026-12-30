import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Section 10. The total response for an arbitrary measurable shape
taking values in [1,2]. The parameter u absorbs the scale 6 t^2 / π^2. -/
noncomputable section
namespace CountResponse
open Real Set MeasureTheory Filter

def H (z : ℝ) := (1-2*z)*Real.exp (-z)

theorem derivative (z : ℝ) : HasDerivAt H ((2*z-3)*Real.exp (-z)) z := by
  have h₁ : HasDerivAt (fun x : ℝ => 1-2*x) (0-2*1) z :=
    (hasDerivAt_const z (1:ℝ)).sub ((hasDerivAt_id' z).const_mul 2)
  have h₂ : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-z)*(-1)) z :=
    (hasDerivAt_id' z).neg.exp
  convert h₁.mul h₂ using 1
  ring

theorem cont : Continuous H := continuous_iff_continuousAt.mpr
  (fun z => (derivative z).continuousAt)

theorem decreases : StrictAntiOn H (Iic 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Iic _) cont.continuousOn ?_
  intro z hz
  rw [interior_Iic, mem_Iio] at hz
  rw [(derivative z).deriv]
  exact mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos _)

theorem bound (u x : ℝ) (hu : 0 ≤ u) (hx : x ∈ Icc (1:ℝ) 2) :
    ‖H (u*x)‖ ≤ 1+4*u := by
  have h : 0 ≤ u*x := mul_nonneg hu (by linarith [hx.1])
  rw [Real.norm_eq_abs, H, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine (mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr h))).trans ?_
  rw [abs_le]
  constructor <;> nlinarith [hx.2]

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
  (R : X → ℝ)

def response (u : ℝ) := ∫ x, H (u*R x) ∂μ

theorem integrable_response (hm : Measurable R) (hr : ∀ x, R x ∈ Icc (1:ℝ) 2)
    {u : ℝ} (hu : 0 ≤ u) : Integrable (fun x => H (u*R x)) μ := by
  refine (integrable_const (μ := μ) (1+4*u)).mono'
    (cont.measurable.comp (measurable_const.mul hm)).aestronglyMeasurable ?_
  exact Eventually.of_forall (fun x => bound u _ hu (hr x))

theorem continuous_response (hm : Measurable R) (hr : ∀ x, R x ∈ Icc (1:ℝ) 2) :
    ContinuousOn (response μ R) (Icc (1/4) (1/2)) := by
  refine continuousOn_of_dominated (μ := μ) (F := fun u x => H (u*R x))
    (fun _ _ => (cont.measurable.comp (measurable_const.mul hm)).aestronglyMeasurable)
    ?_ (integrable_const (3:ℝ)) ?_
  · intro u hu
    exact Eventually.of_forall (fun x => (bound u _ (by linarith [hu.1]) (hr x)).trans
      (by linarith [hu.2]))
  · exact Eventually.of_forall (fun x =>
      (cont.comp (continuous_id'.mul continuous_const)).continuousOn)

theorem strict_integral {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ x, f x < g x) : (∫ x, f x ∂μ) < ∫ x, g x ∂μ := by
  have hs : Function.support (g-f) = univ := by
    ext x
    simp only [Function.mem_support, Pi.sub_apply, mem_univ, iff_true]
    exact (sub_pos.mpr (h x)).ne'
  have hp := (integral_pos_iff_support_of_nonneg
    (show 0 ≤ g-f from fun x => (sub_pos.mpr (h x)).le) (hg.sub hf)).mpr
    (by rw [hs, measure_univ]; exact zero_lt_one)
  simp only [Pi.sub_apply] at hp
  rwa [integral_sub hg hf, sub_pos] at hp

theorem strict_response (hm : Measurable R) (hr : ∀ x, R x ∈ Icc (1:ℝ) 2) :
    StrictAntiOn (response μ R) (Icc (1/4) (1/2)) := by
  intro u hu v hv huv
  apply strict_integral μ (integrable_response μ R hm hr (by linarith [hv.1] : 0 ≤ v))
    (integrable_response μ R hm hr (by linarith [hu.1] : 0 ≤ u))
  intro x
  have hx := hr x
  have h1 := mul_lt_mul_of_pos_right huv (by linarith [hx.1] : 0 < R x)
  have h2 : v*R x ≤ 1 := by nlinarith [hv.2, hx.1, hx.2]
  exact decreases (h1.le.trans h2) h2 h1

theorem below (hm : Measurable R) (hr : ∀ x, R x ∈ Icc (1:ℝ) 2)
    {u : ℝ} (hu : u < 1/4) (h0 : 0 ≤ u) : 0 < response μ R u := by
  have h := strict_integral μ (integrable_const (0:ℝ)) (integrable_response μ R hm hr h0)
    (fun x => mul_pos (show 0 < 1-2*(u*R x) by nlinarith [(hr x).2]) (Real.exp_pos _))
  simpa only [integral_zero, response] using h

theorem above (hm : Measurable R) (hr : ∀ x, R x ∈ Icc (1:ℝ) 2)
    {u : ℝ} (hu : 1/2 < u) : response μ R u < 0 := by
  have h0 : 0 ≤ u := by linarith
  have h := strict_integral μ (integrable_response μ R hm hr h0) (integrable_const (0:ℝ))
    (fun x => mul_neg_of_neg_of_pos (show 1-2*(u*R x) < 0 by nlinarith [(hr x).1])
      (Real.exp_pos _))
  simpa only [integral_zero, response] using h

theorem zero_range (hm : Measurable R) (hr : ∀ x, R x ∈ Icc (1:ℝ) 2)
    {u : ℝ} (hu : 0 ≤ u) (he : response μ R u = 0) : u ∈ Icc (1/4) (1/2) := by
  constructor
  · by_contra! h
    exact (below μ R hm hr h hu).ne he.symm
  · by_contra! h
    exact (above μ R hm hr h).ne he

/-- Existence and uniqueness for every probability space and every
measurable shape with values in [1,2], including constant shapes. -/
theorem unique_zero (hm : Measurable R) (hr : ∀ x, R x ∈ Icc (1:ℝ) 2) :
    ∃! u : ℝ, 0 ≤ u ∧ response μ R u = 0 := by
  have hp : 0 ≤ response μ R (1/4) := by
    apply integral_nonneg
    intro x
    exact mul_nonneg (by linarith [(hr x).2] : 0 ≤ 1-2*(1/4*R x)) (Real.exp_pos _).le
  have hn : response μ R (1/2) ≤ 0 := by
    apply integral_nonpos
    intro x
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [(hr x).1] : 1-2*(1/2*R x) ≤ 0)
      (Real.exp_pos _).le
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc' (by norm_num : (1:ℝ)/4 ≤ 1/2)
    (continuous_response μ R hm hr) (show (0:ℝ) ∈ Icc _ _ from ⟨hn,hp⟩)
  refine ⟨u, ⟨by linarith [hu.1], he⟩, ?_⟩
  intro v hv
  exact (strict_response μ R hm hr).injOn
    (zero_range μ R hm hr hv.1 hv.2) hu (hv.2.trans he.symm)

/-- Once the two endpoint signs of a certificate are supplied, they enclose
every nonnegative zero of the total response. -/
theorem signed_interval (hm : Measurable R) (hr : ∀ x, R x ∈ Icc (1:ℝ) 2)
    {l u h : ℝ} (hl : l ∈ Icc (1/4:ℝ) (1/2)) (hh : h ∈ Icc (1/4:ℝ) (1/2))
    (hp : 0 < response μ R l) (hn : response μ R h < 0)
    (hu : 0 ≤ u) (hz : response μ R u = 0) : l < u ∧ u < h := by
  have hi := zero_range μ R hm hr hu hz
  have hm' := (strict_response μ R hm hr).antitoneOn
  constructor
  · by_contra! ha
    linarith [hm' hi hl ha]
  · by_contra! ha
    linarith [hm' hh hi ha]

end CountResponse
