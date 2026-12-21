import RandomGrid.Dilation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Direct quadrature on the mesh j/(h+j), without a change of variables. -/
namespace RandomGrid.Directions
open Finset Real MeasureTheory
noncomputable section

structure Regular (F : ℝ → ℝ) (B K : ℝ) : Prop where
  bound : 0 ≤ B
  lip : 0 ≤ K
  norm : ∀ x ∈ Set.Icc (0:ℝ) (1/2), |F x| ≤ B
  diff : ∀ x ∈ Set.Icc (0:ℝ) (1/2), ∀ y ∈ Set.Icc (0:ℝ) (1/2),
    |F x - F y| ≤ K * |x-y|

variable {h j : ℕ} {F : ℝ → ℝ} {B K : ℝ}

theorem mesh_step (hh : 0 < h) (j : ℕ) :
    normalY h (j+1) - normalY h j = (h:ℝ)/(((h:ℝ)+j)*((h:ℝ)+j+1)) := by
  unfold normalY
  push_cast
  field_simp
  ring

theorem mesh_bounds (hh : 0 < h) (hj : j < h) :
    0 ≤ normalY h j ∧ normalY h j ≤ normalY h (j+1) ∧
    normalY h (j+1) ≤ 1/2 ∧ normalY h (j+1) - normalY h j ≤ 1/(h:ℝ) := by
  refine ⟨by unfold normalY; positivity,sub_nonneg.mp (by rw [mesh_step hh]; positivity),?_,?_⟩
  · unfold normalY
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [show ((j+1:ℕ):ℝ) ≤ h by exact_mod_cast hj]
  · rw [mesh_step hh,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact mul_le_mul (by simp) (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)])
      (by positivity) (by positivity)

theorem Regular.cell_integrable (hf : Regular F B K) (hh : 0 < h) (hj : j < h) :
    IntervalIntegrable F volume (normalY h j) (normalY h (j+1)) := by
  have hl : LipschitzOnWith ⟨K,hf.lip⟩ F (Set.Icc (0:ℝ) (1/2)) :=
    LipschitzOnWith.of_dist_le_mul (fun x hx y hy => by
      simpa only [Real.dist_eq] using hf.diff x hx y hy)
  obtain ⟨ha,hb,hc,_⟩ := mesh_bounds hh hj
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hb]
  exact hl.continuousOn.mono (Set.Icc_subset_Icc ha hc)

theorem Regular.cell (hf : Regular F B K) (hh : 0 < h) (hj : j < h) :
    |h * term F (h,j) - ∫ x in normalY h j..normalY h (j+1), F x| ≤
      ((B+K)/h) * (normalY h (j+1)-normalY h j) := by
  let c := (1+1/((h:ℝ)+j)) * F (normalY h j)
  obtain ⟨ha,hb,hc,hd⟩ := mesh_bounds hh hj
  have he : (h:ℝ) * term F (h,j) = ∫ _x in normalY h j..normalY h (j+1), c := by
    rw [intervalIntegral.integral_const,smul_eq_mul,mesh_step hh]
    simp only [term,c]
    field_simp
    ring
  rw [he,← intervalIntegral.integral_sub intervalIntegrable_const (hf.cell_integrable hh hj),
    ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (B+K)/h) ?_).trans
    (by rw [abs_of_nonneg (sub_nonneg.mpr hb)])
  intro x hx
  rw [Set.uIoc_of_le hb] at hx
  have ha' : normalY h j ∈ Set.Icc (0:ℝ) (1/2) := ⟨ha,hb.trans hc⟩
  have hx' : x ∈ Set.Icc (0:ℝ) (1/2) := ⟨ha.trans hx.1.le,hx.2.trans hc⟩
  rw [Real.norm_eq_abs,show c-F x = F (normalY h j)/((h:ℝ)+j) + (F (normalY h j)-F x)
    by unfold c; ring,add_div]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ h+j)]
    exact (div_le_div_of_nonneg_right (hf.norm _ ha') (by positivity)).trans
      (div_le_div_of_nonneg_left hf.bound (by positivity) (by simp))
  · refine (hf.diff _ ha' _ hx').trans ?_
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hx.1.le),div_eq_mul_one_div K]
    exact mul_le_mul_of_nonneg_left ((sub_le_sub hx.2 le_rfl).trans hd) hf.lip

end
end RandomGrid.Directions
