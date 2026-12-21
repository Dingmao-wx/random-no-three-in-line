import RandomGrid.ScanCoefficient
import RandomGrid.TiltedEvent

/-! The only missing input to the count at this stage is a uniform
bound for retirement under the frozen-weight tilt. -/
namespace RandomGrid.Scan.Params
open Real Directions Filter Finset Topology
noncomputable section

theorem Retirement.witness (hr : Retirement) (k : ℕ → ℕ) (w : ∀ n, Point n → ℝ)
    (C : ℝ) (hw : ScanWeights w C)
    (hk : Tendsto (fun n => (k n:ℝ)/n) atTop (𝓝 0))
    (hg : ∀ a : ℕ, Tendsto (fun n => (k n:ℝ)/logN n^a) atTop atTop) :
    MomentWitness k w := by
  let t := fun n : ℕ => 3*C*((k n:ℝ)/n)
  have ht : Tendsto t atTop (𝓝 0) := by simpa only [mul_zero] using hk.const_mul (3*C)
  have hC := hw.pos
  refine ⟨log (3*C+1),deviationConst,fun n => coefficient n (t n),log_nonneg (by linarith),
    coefficient_limit ht,?_⟩
  filter_upwards [hr.mean,hw.mass,hw.bound,ht.eventually_lt_const (by norm_num : (0:ℝ)<1/1000),
    logN_top.eventually_ge_atTop 20,eventually_gt_atTop (0:ℕ),eventually_polylog 1 128,
    (hg 13).eventually_ge_atTop 1] with n hm hmass hb ht' hl hn hN hg'
  have hp : 0 < logN n := by linarith
  rw [one_mul] at hN
  rw [le_div_iff₀ (by positivity),one_mul] at hg'
  have hk' : 0 < k n := by exact_mod_cast (pow_pos hp 13).trans_le hg'
  let u := fun x => target n (k n) * w n x
  have hW : 0 ≤ target n (k n) := by rw [target_eq]; positivity
  have hu (x : Point n) : 0 ≤ u x := mul_nonneg hW (hw.nn n x)
  have hu' (x : Point n) : u x ≤ t n/n := by
    refine (mul_le_mul (target_upper n (k n) (by linarith)).2 (hb x)
      (hw.nn n x) (by positivity)).trans_eq ?_
    unfold t
    ring
  obtain ⟨c,hc,he⟩ := prepare hn hl hN (by unfold t; positivity) ht'.le hu hu'
  have he' : ∑ x, c.u x = target n (k n) := by
    rw [he]
    simp only [u,← mul_sum,hmass,mul_one]
  have hmean := hm c hc
  rw [he'] at hmean
  obtain ⟨ha,hb',hd⟩ := hc.toTuning.output_size he' hg' hmean
  exact ⟨c.output,ha,hb',hd,hc.toTuning.entropy hk' hC he (by rw [he]; exact hu')⟩

theorem Retirement.counts (hr : Retirement) : CountInputs gamma :=
  counts_of_moments hr.witness

end
end RandomGrid.Scan.Params
