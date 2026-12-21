import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The two endpoint regimes of the overlap exponent (§5).
Use w = q^(1/3). This removes the removable singularity at q = 1. -/
namespace RandomGrid
open Filter Set Topology
noncomputable section

def rate (γ s : ℝ) := s - γ * s ^ 3

def Phi (γ s q z : ℝ) :=
  q * s - (q - 1) * z - q * γ * (s - (1 - q ^ (-(1/3 : ℝ))) * z) ^ 3

def slopeArg (s w x : ℝ) := w * s - (w - 1) * x
def curve (γ s w x : ℝ) :=
  w ^ 3 * s - (w ^ 3 - 1) * x - γ * slopeArg s w x ^ 3

variable {γ s w x y q : ℝ}

theorem cube_root_cube (hq : 0 < q) : (q ^ (1/3 : ℝ)) ^ (3:ℕ) = q := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]
  norm_num

theorem Phi_eq_curve (γ s z : ℝ) (hq : 0 < q) :
    Phi γ s q z = curve γ s (q ^ (1/3 : ℝ)) z := by
  let w := q ^ (1/3 : ℝ)
  have hw : 0 < w := Real.rpow_pos_of_pos hq _
  have hc : w ^ 3 = q := cube_root_cube hq
  have he : w * (s - (1 - w⁻¹) * z) = slopeArg s w z := by
    unfold slopeArg
    rw [mul_sub, ← mul_assoc, mul_sub, mul_inv_cancel₀ hw.ne', mul_one]
  unfold Phi
  rw [Real.rpow_neg hq.le]
  change q * s - (q - 1) * z - q * γ * (s - (1 - w⁻¹) * z)^3 = curve γ s w z
  unfold curve
  rw [← he, mul_pow, hc]
  ring

theorem curve_left (γ s w : ℝ) : curve γ s w 0 = w^3 * rate γ s := by
  unfold curve rate slopeArg
  ring

theorem curve_right (γ s w : ℝ) : curve γ s w s = rate γ s := by
  unfold curve rate slopeArg
  ring

theorem slopeArg_bounds (hw : 1 < w) (hx : x ∈ Icc 0 s) :
    s ≤ slopeArg s w x ∧ slopeArg s w x ≤ w*s := by
  unfold slopeArg
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hw.le) (sub_nonneg.mpr hx.2)]
  · exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr hw.le) hx.1)

theorem curve_difference (γ s w x y : ℝ) :
    curve γ s w y - curve γ s w x = (w-1)*(y-x) *
      (γ * (slopeArg s w x ^ 2 + slopeArg s w x * slopeArg s w y + slopeArg s w y ^ 2)
        - (1 + w + w^2)) := by
  unfold curve slopeArg
  ring

theorem curve_decreasing (hg : 0 ≤ γ) (hs : 0 ≤ s) (hw : 1 < w)
    (h : 3 * γ * (w*s)^2 < 1 + w + w^2) : StrictAntiOn (curve γ s w) (Icc 0 s) := by
  intro x hx y hy hxy
  obtain ⟨hx₁, hx₂⟩ := slopeArg_bounds hw hx
  obtain ⟨hy₁, hy₂⟩ := slopeArg_bounds hw hy
  have hx₀ := hs.trans hx₁
  have hy₀ := hs.trans hy₁
  have h₀ := hx₀.trans hx₂
  have hsum : slopeArg s w x ^ 2 + slopeArg s w x * slopeArg s w y + slopeArg s w y ^ 2
      ≤ 3*(w*s)^2 := by
    nlinarith [pow_le_pow_left₀ hx₀ hx₂ 2, pow_le_pow_left₀ hy₀ hy₂ 2,
      mul_le_mul hx₂ hy₂ hy₀ h₀]
  apply sub_neg.mp
  rw [curve_difference]
  apply mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr hw) (sub_pos.mpr hxy))
  linarith [mul_le_mul_of_nonneg_left hsum hg]

theorem curve_increasing (hg : 0 ≤ γ) (hs : 0 ≤ s) (hw : 1 < w)
    (h : 1 + w + w^2 < 3 * γ * s^2) : StrictMonoOn (curve γ s w) (Icc 0 s) := by
  intro x hx y hy hxy
  have hx₁ := (slopeArg_bounds hw hx).1
  have hy₁ := (slopeArg_bounds hw hy).1
  have hsum : 3*s^2 ≤
      slopeArg s w x ^ 2 + slopeArg s w x * slopeArg s w y + slopeArg s w y ^ 2 := by
    nlinarith [pow_le_pow_left₀ hs hx₁ 2, pow_le_pow_left₀ hs hy₁ 2,
      mul_le_mul hx₁ hy₁ hs (hs.trans hx₁)]
  apply sub_pos.mp
  rw [curve_difference]
  apply mul_pos (mul_pos (sub_pos.mpr hw) (sub_pos.mpr hxy))
  linarith [mul_le_mul_of_nonneg_left hsum hg]

theorem endpoints (γ s : ℝ) (hq : 0 < q) :
    Phi γ s q 0 = q * rate γ s ∧ Phi γ s q s = rate γ s := by
  rw [Phi_eq_curve γ s _ hq, Phi_eq_curve γ s s hq, curve_left, curve_right,
    cube_root_cube hq]
  exact ⟨rfl, rfl⟩

theorem phase_below (hg : 0 ≤ γ) (hs : 0 ≤ s) (h : γ*s^2 < 1) :
    ∀ᶠ q in 𝓝[>] (1:ℝ), StrictAntiOn (Phi γ s q) (Icc 0 s) := by
  have h₁ : ∀ᶠ w in 𝓝 (1:ℝ), 3 * γ * (w*s)^2 < 1 + w + w^2 :=
    (show Continuous (fun w : ℝ => 3 * γ * (w*s)^2) by fun_prop).continuousAt.eventually_lt
      (show Continuous (fun w : ℝ => 1 + w + w^2) by fun_prop).continuousAt
      (by simp only [one_mul, one_pow]; linarith)
  have ht : Tendsto (fun q : ℝ => q ^ (1/3:ℝ)) (𝓝[>] 1) (𝓝 1) := by
    simpa only [Real.one_rpow] using
      (Real.continuousAt_rpow_const 1 (1/3:ℝ) (Or.inl one_ne_zero)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (1:ℝ)))
  filter_upwards [ht.eventually h₁, self_mem_nhdsWithin] with q hq hq'
  have hq1 : 1 < q := hq'
  have hq0 := zero_lt_one.trans hq1
  rw [show Phi γ s q = curve γ s (q ^ (1/3:ℝ)) from funext fun z => Phi_eq_curve γ s z hq0]
  exact curve_decreasing hg hs (Real.one_lt_rpow hq1 (by norm_num)) hq

theorem phase_above (hg : 0 ≤ γ) (hs : 0 ≤ s) (h : 1 < γ*s^2) :
    ∀ᶠ q in 𝓝[>] (1:ℝ), StrictMonoOn (Phi γ s q) (Icc 0 s) := by
  have h₁ : ∀ᶠ w in 𝓝 (1:ℝ), 1 + w + w^2 < 3 * γ * s^2 :=
    (show Continuous (fun w : ℝ => 1 + w + w^2) by fun_prop).continuousAt.eventually_lt
      (show Continuous (fun _ : ℝ => 3 * γ * s^2) by fun_prop).continuousAt
      (by simp only [one_pow]; linarith)
  have ht : Tendsto (fun q : ℝ => q ^ (1/3:ℝ)) (𝓝[>] 1) (𝓝 1) := by
    simpa only [Real.one_rpow] using
      (Real.continuousAt_rpow_const 1 (1/3:ℝ) (Or.inl one_ne_zero)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (1:ℝ)))
  filter_upwards [ht.eventually h₁, self_mem_nhdsWithin] with q hq hq'
  have hq1 : 1 < q := hq'
  have hq0 := zero_lt_one.trans hq1
  rw [show Phi γ s q = curve γ s (q ^ (1/3:ℝ)) from funext fun z => Phi_eq_curve γ s z hq0]
  exact curve_increasing hg hs (Real.one_lt_rpow hq1 (by norm_num)) hq

end
end RandomGrid
