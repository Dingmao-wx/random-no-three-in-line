import RandomGrid.DirectionCell

/-! A uniform O(h⁻²) error on each complete row, excluding j=0. -/
namespace RandomGrid.Directions
open Finset Real MeasureTheory
noncomputable section

def integral (F : ℝ → ℝ) := ∫ x in (0:ℝ)..(1/2), F x
def row (F : ℝ → ℝ) (h : ℕ) := ∑ j ∈ Ico 1 h, term F (h,j)
variable {h : ℕ} {F : ℝ → ℝ} {B K : ℝ}

theorem Regular.integral_bound (hf : Regular F B K) :
    |integral F| ≤ B := by
  rw [integral,← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B) ?_).trans ?_
  · intro x hx
    rw [Set.uIoc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at hx
    rw [Real.norm_eq_abs]
    exact hf.norm x ⟨hx.1.le,hx.2⟩
  · rw [sub_zero,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    linarith [hf.bound]

theorem Regular.row_zero (hf : Regular F B K) (hh : 0 < h) :
    |(h:ℝ) * (∑ j ∈ range h, term F (h,j)) - integral F| ≤ (B+K)/h * (1/2) := by
  have hi := intervalIntegral.sum_integral_adjacent_intervals (a := normalY h)
    (n := h) (fun _ hj => hf.cell_integrable hh hj)
  have h₀ : normalY h 0 = 0 := by simp [normalY]
  have h₁ : normalY h h = 1/2 := by unfold normalY; field_simp; ring
  rw [h₀,h₁] at hi
  rw [integral,← hi,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (sum_le_sum (fun j hj => hf.cell hh (mem_range.mp hj))) ?_
  rw [← mul_sum,sum_range_sub,h₀,h₁,sub_zero]

theorem Regular.row_error (hf : Regular F B K) (hh : 0 < h) :
    |row F h - (h:ℝ)⁻¹ * integral F| ≤ (2*B+K)*(1/(h:ℝ)^2) := by
  have hp : (0:ℝ) < h := by positivity
  have he : term F (h,0) = F 0 / (h:ℝ)^2 := by simp [term,normalY]
  have hb : |term F (h,0)| ≤ B / (h:ℝ)^2 := by
    rw [he,abs_div,abs_of_nonneg (sq_nonneg (h:ℝ))]
    exact div_le_div_of_nonneg_right (hf.norm 0 (by simp)) (sq_nonneg _)
  have hr := hf.row_zero hh
  have heq : row F h - (h:ℝ)⁻¹ * integral F =
      ((h:ℝ) * (∑ j ∈ range h, term F (h,j)) - integral F)/h - term F (h,0) := by
    rw [row,sum_Ico_eq_sub _ (by omega : 1 ≤ h),sum_range_one]
    field_simp
    ring
  rw [heq]
  refine (abs_sub _ _).trans ?_
  rw [abs_div,abs_of_pos hp]
  refine (add_le_add (div_le_div_of_nonneg_right hr hp.le) hb).trans ?_
  rw [show (B+K)/h * (1/2) / h + B/(h:ℝ)^2 = ((B+K)/2+B) * (1/(h:ℝ)^2)
    by ring]
  exact mul_le_mul_of_nonneg_right (by linarith [hf.bound,hf.lip]) (by positivity)

theorem sum_rows (F : ℝ → ℝ) (H : ℕ) :
    full F H = ∑ h ∈ Icc 1 H, row F h := by
  symm
  simp only [row]
  rw [sum_sigma',full]
  refine sum_bij (fun z _ => (z.1,z.2)) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨h,j⟩ hz
    simp only [mem_sigma,mem_Icc,mem_Ico] at hz
    exact mem_triangle.mpr ⟨hz.2.1,hz.2.2,hz.1.2⟩
  · rintro ⟨h,j⟩ _ ⟨u,v⟩ _ he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    rfl
  · rintro ⟨h,j⟩ hz
    obtain ⟨ha,hb,hc⟩ := mem_triangle.mp hz
    refine ⟨⟨h,j⟩,?_,rfl⟩
    simp only [mem_sigma,mem_Icc,mem_Ico]
    omega

end
end RandomGrid.Directions
