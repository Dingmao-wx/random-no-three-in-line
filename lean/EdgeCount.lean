import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Section 6 of edge-count.tex. Projection and integrated gains for finite mark laws. -/
noncomputable section
namespace EdgeCount
open Finset MeasureTheory
open scoped Interval

theorem abs_across_zero (a b : ℝ) (ha : a ≤ 0) (hb : 0 ≤ b) :
    (∫ t in a..b, |t|) = (a^2+b^2)/2 := by
  have h₁ : (∫ t in a..0, |t|) = ∫ t in a..0, -t := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le ha] at hx
    exact abs_of_nonpos hx.2
  have h₂ : (∫ t in (0:ℝ)..b, |t|) = ∫ t in (0:ℝ)..b, t := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hb] at hx
    exact abs_of_nonneg hx.1
  have hcont : Continuous (fun t : ℝ => |t|) := continuous_id.abs
  rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable a 0 (μ := volume))
        (hcont.intervalIntegrable 0 b (μ := volume)),
      h₁, h₂, intervalIntegral.integral_neg, integral_id, integral_id]
  ring

theorem shifted_abs (R y : ℝ) (h : |y| ≤ R) :
    (∫ t in (-R)..R, |t+y|) = R^2 + y^2 := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  rw [intervalIntegral.integral_comp_add_right (fun t : ℝ => |t|) y,
      abs_across_zero _ _ (by linarith) (by linarith)]
  ring

variable {ι : Type*} (s : Finset ι) (p X : ι → ℝ)

def gain (a : ℝ) : ℝ := (∑ i ∈ s, p i * |a + X i|) - |a|

theorem mean_score (a : ℝ) (hp : ∑ i ∈ s, p i = 1)
    (hc : ∑ i ∈ s, p i * X i = 0) :
    ∑ i ∈ s, p i * (a + X i) = a := by
  simp only [mul_add, sum_add_distrib, ← sum_mul, hp, hc, one_mul, add_zero]

theorem gain_nonneg (a : ℝ) (h : ∀ i ∈ s, 0 ≤ p i)
    (hp : ∑ i ∈ s, p i = 1) (hc : ∑ i ∈ s, p i * X i = 0) :
    0 ≤ gain s p X a := by
  apply sub_nonneg.mpr
  have H := abs_sum_le_sum_abs (fun i => p i * (a + X i)) s
  rw [mean_score s p X a hp hc] at H
  refine H.trans_eq (sum_congr rfl ?_)
  intro i hi
  rw [abs_mul, abs_of_nonneg (h i hi)]

theorem integrated_gain (R b : ℝ)
    (hb : |b| ≤ R) (h : ∀ i ∈ s, |b + X i| ≤ R)
    (hp : ∑ i ∈ s, p i = 1) (hc : ∑ i ∈ s, p i * X i = 0) :
    (∫ t in (-R)..R, gain s p X (t+b)) = ∑ i ∈ s, p i * X i ^ 2 := by
  let f : ι → ℝ → ℝ := fun i t => p i * |t + (b + X i)|
  have hf (i : ι) : Continuous (f i) :=
    continuous_const.mul ((continuous_id.add continuous_const).abs)
  have hsum : Continuous (fun t => ∑ i ∈ s, f i t) :=
    continuous_finset_sum _ (fun i _ => hf i)
  simp only [gain, add_assoc]
  change (∫ t in (-R)..R, (∑ i ∈ s, f i t) - |t+b|) = _
  have hcont : Continuous (fun t : ℝ => |t+b|) := (continuous_id.add continuous_const).abs
  rw [intervalIntegral.integral_sub (hsum.intervalIntegrable _ _)
        (hcont.intervalIntegrable _ _),
      intervalIntegral.integral_finset_sum (f := f)
        (fun i _ => (hf i).intervalIntegrable _ _), shifted_abs _ _ hb]
  have aux : (∑ i ∈ s, ∫ t in (-R)..R, f i t) =
      ∑ i ∈ s, (p i * (R^2+b^2) + (p i * X i)*(2*b) + p i * X i^2) := by
    refine sum_congr rfl ?_
    intro i hi
    dsimp [f]
    rw [intervalIntegral.integral_const_mul, shifted_abs _ _ (h i hi)]
    ring
  rw [aux, sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, hp, hc]
  ring

theorem finite_projection (a : ℝ) (hp : ∑ i ∈ s, p i = 1)
    (hc : ∑ i ∈ s, p i * X i = 0) (h : ∀ i ∈ s, 0 ≤ p i) :
    (∑ i ∈ s, |p i * (a + X i)|) - |∑ i ∈ s, p i * (a + X i)| = gain s p X a := by
  rw [mean_score s p X a hp hc]
  unfold gain
  congr 1
  refine sum_congr rfl ?_
  intro i hi
  rw [abs_mul, abs_of_nonneg (h i hi)]

theorem outside_support (a : ℝ) (hp : ∑ i ∈ s, p i = 1)
    (hc : ∑ i ∈ s, p i * X i = 0) (h : ∀ i ∈ s, |X i| ≤ |a|) :
    gain s p X a = 0 := by
  apply sub_eq_zero.mpr
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha]
    refine Eq.trans ?_ (mean_score s p X a hp hc)
    refine sum_congr rfl ?_
    intro i hi
    have hl := (abs_le.mp (h i hi)).1
    rw [abs_of_nonneg ha] at hl
    rw [abs_of_nonneg (by linarith : 0 ≤ a + X i)]
  · rw [abs_of_nonpos ha]
    have H := congrArg Neg.neg (mean_score s p X a hp hc)
    rw [← sum_neg_distrib] at H
    refine Eq.trans ?_ H
    refine sum_congr rfl ?_
    intro i hi
    have hu := (abs_le.mp (h i hi)).2
    rw [abs_of_nonpos ha] at hu
    rw [abs_of_nonpos (by linarith : a + X i ≤ 0), mul_neg]

theorem root_slope (j x : ℝ) (h : (j-x)^2 = x) :
    (2*(j-x)+1)^2 = 4*j+1 := by
  nlinarith

theorem root_expansion (j x t : ℝ) (h : (j-x)^2 = x) :
    (j-(x+t))^2-(x+t) = -(2*(j-x)+1)*t+t^2 := by
  nlinarith

theorem projected_score (θ c b b' d m j v z w : ℝ) (hd : d = j-m) :
    θ*(b*d+z) + c/2*((b*d+z)^2 - m*(b^2+v) + d*(b'-v) + w) =
    (θ*b*d + c/2*(b^2*(d^2-m) + d*b')) +
    ((θ+c*b*d)*z + c/2*(z^2 - j*v + w)) := by
  rw [hd]
  ring

theorem atom_mass (c d x j v r : ℝ) (hd : d^2 = x)
    (hx : x ≠ 0) (hr : r ≠ 0) :
    (c * (4*d^2*j*v) / (2*r)) / (2*x) = c*j*v/r := by
  rw [hd]
  field_simp
  ring

end EdgeCount
