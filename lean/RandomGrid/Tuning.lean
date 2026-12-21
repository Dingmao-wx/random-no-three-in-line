import RandomGrid.PairTail
import RandomGrid.LineTail
import RandomGrid.LogDecay

/-! Uniform concrete bounds for each index of the two stopping tests. -/
namespace RandomGrid.Scan.Params
open Real Filter Finset
noncomputable section
variable {n : ℕ} {c : Params n}

structure Tuning (c : Params n) : Prop where
  pos : 0 < n
  large : 20 ≤ logN n
  beta : c.β = 1/logN n^32
  tau : c.τ = 1/logN n^12
  rho : c.ρ = 1/logN n^30
  cut : c.E = ⌈logN n ^ 3⌉₊
  point : ∀ i, c.u i ≤ (1/2)/(n:ℝ)

namespace Tuning
variable (h : c.Tuning)
include h

theorem log_pos : 0 < logN n := by linarith [h.large]
theorem rho_pos : 0 < c.ρ := by
  have := h.log_pos
  rw [h.rho]
  positivity

theorem rho_le : c.ρ ≤ 1 := by
  have := h.log_pos
  rw [h.rho,div_le_one (by positivity)]
  exact one_le_pow₀ (by linarith [h.large])

theorem slack : 108*c.β ≤ c.ρ/2 := by
  have := h.log_pos
  rw [h.beta,h.rho,mul_one_div,← div_mul_eq_div_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hs : 216 ≤ logN n^2 := by nlinarith [h.large]
  linarith [mul_le_mul_of_nonneg_left hs (pow_nonneg this.le 30)]

theorem step_ratio :
    c.stepCost ⌈root3 n⌉₊ 108/(c.ρ/2) ≤ 60000*logN n^42/root3 n := by
  have hn := h.pos
  have hl := h.log_pos
  have hr : 0 < root3 n := exp_pos _
  rw [stepCost,h.cut,h.rho]
  norm_num only [Nat.cast_ofNat]
  refine (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (extension_estimate hn (by linarith [h.large])) (by positivity))
    (by positivity)).trans_eq ?_
  rw [← root3_cube hn]
  field_simp
  ring

theorem single_line (d : Dir n) (x : Point n) :
    c.chance (c.lineFailure d x) ≤ 1/(n:ℝ)^10 :=
  (c.line_tail (by linarith [h.large]) h.beta h.tau h.rho d x).trans
    (gaussian_decay h.pos h.large)

theorem single_pair (hd : productCost 108*(60000*logN n^42/root3 n)^36 ≤ 1/(n:ℝ)^10)
    (x y : Point n) : c.chance (c.violation x y) ≤ 1/(n:ℝ)^10 := by
  have hh : 0 < ⌈root3 n⌉₊ := Nat.ceil_pos.mpr (exp_pos _)
  refine (c.Q_tail h.pos h.point h.rho_pos h.rho_le h.slack hh x y).trans
    (le_trans ?_ hd)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (div_nonneg (c.stepCost_nn h.pos _ _) (half_pos h.rho_pos).le) h.step_ratio 36)
    (by unfold productCost; positivity)

end Tuning
end
end RandomGrid.Scan.Params
