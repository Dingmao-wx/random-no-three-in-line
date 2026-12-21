import RandomGrid.DirectionRow
import RandomGrid.DirectionError
import Mathlib.NumberTheory.Harmonic.Bounds

/-! Equation (2) with a uniform error for bounded Lipschitz tests. -/
namespace RandomGrid.Directions
open Finset Real
noncomputable section

variable {H : ℕ} {F : ℝ → ℝ} {B K : ℝ}

theorem harmonic_error (hH : 0 < H) :
    |(∑ h ∈ Icc 1 H, (h:ℝ)⁻¹) - logN H| ≤ 1 := by
  have he : (harmonic H : ℝ) = ∑ h ∈ Icc 1 H, (h:ℝ)⁻¹ := by
    simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
  rw [← he,logN]
  have hl := log_le_log (show (0:ℝ) < H by positivity)
    (show (H:ℝ) ≤ ((H+1:ℕ):ℝ) by exact_mod_cast Nat.le_succ H)
  rw [abs_le]
  constructor <;> linarith [log_add_one_le_harmonic H,harmonic_le_one_add_log H]

def rowBound (B K : ℝ) := (2*B+K)*(π^2/6) + B
def directionBound (B K : ℝ) := 4*(rowBound B K + (6/π^2*B)*defect)

theorem Regular.full_error (hf : Regular F B K) (hH : 0 < H) :
    |full F H - logN H * integral F| ≤ rowBound B K := by
  have hb := hf.bound
  have hk := hf.lip
  have he : full F H - logN H * integral F =
      (∑ h ∈ Icc 1 H, (row F h - (h:ℝ)⁻¹ * integral F)) +
      ((∑ h ∈ Icc 1 H, (h:ℝ)⁻¹) - logN H) * integral F := by
    rw [sum_rows,sum_sub_distrib,← sum_mul]
    ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_sum_le_sum_abs _ _).trans
      ((sum_le_sum (fun h hh => hf.row_error (mem_Icc.mp hh).1)).trans ?_)
    rw [← mul_sum,← hasSum_zeta_two.tsum_eq]
    exact mul_le_mul_of_nonneg_left (hasSum_zeta_two.summable.sum_le_tsum _
      (fun _ _ => by positivity)) (by positivity)
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (harmonic_error hH)).trans hf.integral_bound

/-- The primitive direction formula, uniform in F, H, and any auxiliary
parameter for which the same two bounds B and K work. -/
theorem Regular.arithmetic (hf : Regular F B K) (hH : 0 < H) :
    |prim F H - logN H * (6/π^2*integral F)| ≤ directionBound B K := by
  have hb := hf.bound
  have hk := hf.lip
  have he := primitive_error F (show 0 ≤ rowBound B K by unfold rowBound; positivity)
    (fun _ hh => hf.full_error hh) H hH
  have hd : 0 ≤ defect := le_trans (abs_nonneg _) (log_defect (H := 1) Nat.one_pos)
  refine he.trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (mul_le_mul_of_nonneg_right ?_ hd) _) (by norm_num))
  rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 6/π^2)]
  exact mul_le_mul_of_nonneg_left hf.integral_bound (by positivity)

end
end RandomGrid.Directions
