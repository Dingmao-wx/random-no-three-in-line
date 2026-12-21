import RandomGrid.TiltedRisk
import RandomGrid.ScorePath

/-! The entropy estimate for the actual law. A lower bound on the
expected size can be proved separately by controlling retirements. -/
namespace RandomGrid.Scan.Params
open Finset Real Directions
noncomputable section
open scoped Classical
variable {n : ℕ} {c : Params n} {a b : ℝ}

theorem hit_log_bound (ha : 0 ≤ a) (hu : ∀ d i, lineLoad c.u d i ≤ a)
    (x : Point n) :
    c.expect (fun s => hit s x*log (s.Z x)) ≤ c.u x*(c.riskFactor a*risk scanRank c.u x) := by
  rw [c.fair_hit x log]
  have hh := mul_le_mul_of_nonneg_left (tilted_log ha hu x) (c.nonneg x)
  unfold expect at hh
  rw [← Process.run_mul] at hh
  refine le_trans (Process.run_mono ?_) hh
  intro s hs
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (c.frozen_bound x hs) (c.equation6 x hs).1

theorem site_entropy (ha : 0 ≤ a) (hu : ∀ d i, lineLoad c.u d i ≤ a)
    (x : Point n) (hb : 0 < c.u x → b ≤ -log (c.u x)) :
    b*c.expect (fun t => hit t x) - c.riskFactor a*(c.u x*risk scanRank c.u x) ≤
      c.expect (fun t => c.logLoss t x) := by
  rw [mul_left_comm (c.riskFactor a)]
  refine le_trans (sub_le_sub_left (hit_log_bound ha hu x) _) ?_
  unfold expect
  rw [← Process.run_mul,← Process.run_sub]
  apply Process.run_mono
  intro t ht
  have he : b*hit t x ≤ -log (c.u x)*hit t x := by
    rcases (c.nonneg x).eq_or_lt with hz|hp
    · simp [hit,((c.reached_final ht).record_zero hz.symm none).2.2]
    exact mul_le_mul_of_nonneg_right (hb hp) (hit_nn _ _)
  unfold logLoss
  linarith

theorem entropy_grid (ha : 0 ≤ a) (hu : ∀ d i, lineLoad c.u d i ≤ a)
    (hb : ∀ x, 0 < c.u x → b ≤ -log (c.u x)) :
    c.output.mean*b - c.riskFactor a*tripleWeight c.u ≤ c.output.entropy := by
  have hh := sum_le_sum (s := univ) (fun x _ => site_entropy ha hu x (hb x))
  rw [sum_sub_distrib,← mul_sum,← mul_sum,← mean_sum,risk_total (rank_inj n),mul_comm b] at hh
  refine hh.trans (le_trans (le_of_eq ?_) c.entropy_score)
  unfold expect
  rw [← Process.run_sum]
  exact Process.run_congr fun t ht => (c.reached_final ht).loss_sum

theorem entropy_scaled (ha : 0 ≤ a) (hu : ∀ d i, lineLoad c.u d i ≤ a)
    (hb : ∀ x, 0 < c.u x → b ≤ -log (c.u x))
    {W : ℝ} {w : Point n → ℝ} (hw : c.u = fun i => W*w i) :
    c.output.mean*b - c.riskFactor a*W^3*tripleWeight w ≤ c.output.entropy := by
  have he : tripleWeight c.u = W^3*tripleWeight w := by rw [hw,triple_scale]
  rw [mul_assoc (c.riskFactor a),← he]
  exact entropy_grid ha hu hb

end
end RandomGrid.Scan.Params
