import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Section 21. The Gaussian density is used without its normalising constant.
The formula for v below extends the free part analytically beyond [b,a]. -/
namespace GaussianObstacle
open Real Set MeasureTheory
noncomputable section

def E (x : ℝ) := exp (x^2 / 2)
def density (x : ℝ) := exp (-(x^2 / 2))
def area (b x : ℝ) := ∫ t in b..x, E t
def v (b x : ℝ) := density b * (E x - x * area b x)
def slope (b x : ℝ) := -density b * area b x
def Root (a b : ℝ) := area b a = E a / a

theorem deriv_E (x : ℝ) : HasDerivAt E (x * E x) x := by
  unfold E
  convert (((hasDerivAt_id' x).pow 2).div_const 2).exp using 1; ring

theorem deriv_density (x : ℝ) : HasDerivAt density (-x * density x) x := by
  unfold density
  convert (((hasDerivAt_id' x).pow 2).div_const 2).neg.exp using 1; ring

theorem cont_E : Continuous E := continuous_iff_continuousAt.mpr
  fun x => (deriv_E x).continuousAt

theorem deriv_area (b x : ℝ) : HasDerivAt (area b) (E x) x :=
  intervalIntegral.integral_hasDerivAt_right (cont_E.intervalIntegrable _ _)
    (cont_E.stronglyMeasurableAtFilter _ _) cont_E.continuousAt

theorem deriv_v (b x : ℝ) : HasDerivAt (v b) (slope b x) x := by
  unfold v slope
  convert ((deriv_E x).sub ((hasDerivAt_id' x).mul (deriv_area b x))).const_mul (density b)
    using 1; ring

theorem deriv_slope (b x : ℝ) :
    HasDerivAt (slope b) (x * slope b x - v b x) x := by
  unfold slope v
  convert (deriv_area b x).const_mul (-density b) using 1; ring

theorem initial (b : ℝ) : v b b = 1 ∧ slope b b = 0 := by
  simp [v, slope, area, density, E, ← Real.exp_add]

theorem terminal {a b : ℝ} (ha : 0 < a) (h : Root a b) : v b a = 0 := by
  unfold v
  rw [show area b a = _ from h, mul_div_cancel₀ _ ha.ne', sub_self, mul_zero]



theorem area_lower {b a : ℝ} (h : b ≤ a) : a - b ≤ area b a := by
  have hh := intervalIntegral.integral_mono_on h
    (continuous_const.intervalIntegrable b a) (cont_E.intervalIntegrable b a (μ := volume))
    (fun x _ => show 1 ≤ E x from Real.one_le_exp (by positivity))
  simpa [area, intervalIntegral.integral_const] using hh

theorem root_unique {a : ℝ} (ha : 0 < a) : ∃! b, Root a b := by
  let y := E a / a
  have hp : 0 < y := div_pos (exp_pos _) ha
  have hd (x : ℝ) : HasDerivAt (fun u => area u a) (-E x) x :=
    intervalIntegral.integral_hasDerivAt_left (cont_E.intervalIntegrable _ _)
      (cont_E.stronglyMeasurableAtFilter _ _) cont_E.continuousAt
  have hc : Continuous (fun u => area u a) :=
    continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hl : a-y ≤ a := sub_le_self _ hp.le
  have h0 : area a a ≤ y := by simpa [area] using hp.le
  have h1 : y ≤ area (a-y) a := by simpa using area_lower hl
  obtain ⟨b, _, hb⟩ := intermediate_value_Icc' hl hc.continuousOn (show
    y ∈ Icc (area a a) (area (a-y) a) from ⟨h0, h1⟩)
  have hm : StrictAnti (fun u => area u a) :=
    strictAnti_of_deriv_neg fun x => by rw [(hd x).deriv]; exact neg_lt_zero.mpr (exp_pos _)
  exact ⟨b, hb, fun z hz => hm.injective (Eq.trans hz (Eq.symm hb))⟩

theorem root_lt {a b : ℝ} (ha : 0 < a) (h : Root a b) : b < a := by
  by_contra! hba
  have hpos : 0 < area b a := (show area b a = _ from h).symm ▸ div_pos (exp_pos _) ha
  have hsym : area b a = -area a b := intervalIntegral.integral_symm _ _
  linarith [area_lower hba]

theorem decreasing (b : ℝ) : StrictAntiOn (v b) (Ici b) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _) (fun x _ =>
    (deriv_v b x).continuousAt.continuousWithinAt) ?_
  intro x hx
  rw [interior_Ici, mem_Ioi] at hx
  rw [(deriv_v b x).deriv, slope]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (exp_pos _))
    ((sub_pos.mpr hx).trans_le (area_lower hx.le))

theorem in_box {a b x : ℝ} (ha : 0 < a) (h : Root a b) (hx : x ∈ Ico b a) :
    0 < v b x ∧ v b x ≤ 1 := by
  rw [← terminal ha h, ← (initial b).1]
  exact ⟨decreasing b hx.1 (root_lt ha h).le hx.2,
    (decreasing b).antitoneOn (le_refl b) hx.1 hx.1⟩


def payoff (f df : ℝ → ℝ) (x : ℝ) := density x * ((f x)^2 - (df x)^2)

theorem transition_integral {a b : ℝ} (ha : 0 < a) (h : Root a b) :
    (∫ x in b..a, payoff (v b) (slope b) x) = 0 := by
  let flux : ℝ → ℝ := fun x => -(density x * v b x * slope b x)
  have hd (x : ℝ) : HasDerivAt flux (payoff (v b) (slope b) x) x := by
    unfold flux payoff
    convert (((deriv_density x).mul (deriv_v b x)).mul (deriv_slope b x)).neg using 1; ring
  have hc : Continuous (payoff (v b) (slope b)) :=
    continuous_iff_continuousAt.mpr fun x =>
      (deriv_density x).continuousAt.mul (((deriv_v b x).continuousAt.pow 2).sub
        ((deriv_slope b x).continuousAt.pow 2))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hc.intervalIntegrable _ _)]
  simp [flux, terminal ha h, (initial b).2]

def loss (b : ℝ) (f df : ℝ → ℝ) (x : ℝ) :=
  density x * (df x - f x * slope b x / v b x)^2

def boundaryTerm (b : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  -(density x * (f x)^2 * slope b x / v b x)

theorem deriv_boundary {f df : ℝ → ℝ} {x b : ℝ}
    (hd : HasDerivAt f (df x) x) (hp : v b x ≠ 0) :
    HasDerivAt (boundaryTerm b f) (payoff f df x + loss b f df x) x := by
  unfold boundaryTerm payoff loss
  convert ((((deriv_density x).mul (hd.pow 2)).mul (deriv_slope b x)).div
    (deriv_v b x) hp).neg using 1
  field_simp
  ring

/-- A Dirichlet endpoint at c < a avoids the singular quotient at a.
For a compactly supported test on (-∞,a) one can take c above its support. -/
theorem transition_bound {a b c : ℝ} (ha : 0 < a) (h : Root a b)
    (hbc : b ≤ c) (hca : c < a) {f df : ℝ → ℝ}
    (hd : ∀ x ∈ Icc b c, HasDerivAt f (df x) x) (hc : ContinuousOn df (Icc b c))
    (hz : f c = 0) :
    (∫ x in b..c, payoff f df x) ≤ 0 := by
  have hp (x : ℝ) (hx : x ∈ Icc b c) : v b x ≠ 0 :=
    (in_box ha h ⟨hx.1, hx.2.trans_lt hca⟩).1.ne'
  have cf : ContinuousOn f (Icc b c) := fun x hx =>
    (hd x hx).continuousAt.continuousWithinAt
  have cg : ContinuousOn density (Icc b c) := fun x _ =>
    (deriv_density x).continuousAt.continuousWithinAt
  have cv : ContinuousOn (v b) (Icc b c) := fun x _ =>
    (deriv_v b x).continuousAt.continuousWithinAt
  have cs : ContinuousOn (slope b) (Icc b c) := fun x _ =>
    (deriv_slope b x).continuousAt.continuousWithinAt
  have co : ContinuousOn (payoff f df) (Icc b c) :=
    cg.mul ((cf.pow 2).sub (hc.pow 2))
  have cl : ContinuousOn (loss b f df) (Icc b c) :=
    cg.mul ((hc.sub ((cf.mul cs).div cv hp)).pow 2)
  have ho := co.intervalIntegrable_of_Icc hbc (μ := volume)
  have hl := cl.intervalIntegrable_of_Icc hbc (μ := volume)
  calc
    _ ≤ ∫ x in b..c, (payoff f df x + loss b f df x) := by
      refine intervalIntegral.integral_mono_on hbc ho (ho.add hl) ?_
      exact fun x _ => le_add_of_nonneg_right (mul_nonneg (exp_pos _).le (sq_nonneg _))
    _ = boundaryTerm b f c - boundaryTerm b f b := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (ho.add hl)
      rw [uIcc_of_le hbc]
      exact fun x hx => deriv_boundary (hd x hx) (hp x hx)
    _ = 0 := by simp [boundaryTerm, hz, (initial b).2]

/-- Finite-interval upper certificate. The box constraint is needed
only on the part to the left of the free boundary. -/
theorem obstacle_bound {a b c l : ℝ} (ha : 0 < a) (h : Root a b)
    (hlb : l ≤ b) (hbc : b ≤ c) (hca : c < a) {f df : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt f (df x) x) (hc : Continuous df)
    (hb : ∀ x ∈ Icc l b, |f x| ≤ 1) (hz : f c = 0) :
    (∫ x in l..c, payoff f df x) ≤ ∫ x in l..b, density x := by
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have cg : Continuous density :=
    continuous_iff_continuousAt.mpr fun x => (deriv_density x).continuousAt
  have co : Continuous (payoff f df) := cg.mul ((cf.pow 2).sub (hc.pow 2))
  have left : (∫ x in l..b, payoff f df x) ≤ ∫ x in l..b, density x := by
    refine intervalIntegral.integral_mono_on hlb (co.intervalIntegrable _ _)
      (cg.intervalIntegrable _ _) ?_
    intro x hx
    unfold payoff
    apply mul_le_of_le_one_right (exp_pos _).le
    have hh := abs_le.mp (hb x hx)
    nlinarith [hh.1, hh.2, sq_nonneg (df x)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (co.intervalIntegrable l b)
    (co.intervalIntegrable b c)]
  exact (add_le_of_nonpos_right (transition_bound ha h hbc hca (fun x _ => hd x)
    hc.continuousOn hz)).trans left

end
end GaussianObstacle
