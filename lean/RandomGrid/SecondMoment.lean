import RandomGrid.PairHit

/-! Second moment and squared deviation of the actual output size. -/
namespace RandomGrid.Scan.Params
open Real Finset
noncomputable section
open scoped Classical
variable {n : ℕ} {c : Params n} {W : ℝ}

theorem second_sum (c : Params n) :
    c.output.second = ∑ x, ∑ y, c.expect (fun t => hit t x*hit t y) := by
  rw [output,Process.law_second]
  unfold expect
  simp only [← Process.run_sum]
  apply Process.run_congr
  intro t _
  simp only [← mul_sum,← sum_mul,hit_sum,sq]

theorem Tuning.row_bound (h : c.Tuning) (hw : ∑ x, c.u x = W) (x : Point n) :
    (∑ y, c.expect (fun t => hit t x*hit t y)) ≤
      c.u x + c.u x*((1+varianceConst*c.noise)*W+varianceConst*(9*(logN n+1))) := by
  refine (sum_le_sum (s := univ) (fun y _ => h.pair_upper x y)).trans ?_
  rw [sum_add_distrib,sum_ite_eq,if_pos (mem_univ _),← mul_sum,sum_add_distrib,
    ← mul_sum,← mul_sum,hw]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (h.load_sum x) varianceConst_pos.le)) (c.nonneg x))

theorem Tuning.second_bound (h : c.Tuning) (hw : ∑ x, c.u x = W) :
    c.output.second ≤ W^2 +
      (W + varianceConst*(c.noise*W^2+9*(logN n+1)*W)) := by
  rw [second_sum]
  refine (sum_le_sum (s := univ) (fun x _ => h.row_bound hw x)).trans_eq ?_
  rw [sum_add_distrib,← sum_mul,hw]
  ring

theorem Tuning.noise_le (h : c.Tuning) : c.noise ≤ 3/logN n^12 := by
  have hp := h.log_pos
  have hu : 1 ≤ logN n := by linarith [h.large]
  have hh (a : ℕ) (ha : 12 ≤ a) : 1/logN n^a ≤ 1/logN n^12 :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_right₀ hu ha)
  rw [noise,h.beta,h.tau,h.rho]
  rw [show 3/logN n^12 = 3*(1/logN n^12) by ring]
  linarith [hh 32 (by decide),hh 30 (by decide)]

theorem Tuning.deviation_bound (h : c.Tuning) (hw : ∑ x, c.u x = W)
    (hm : (1-1/logN n^12)*W ≤ c.output.mean) :
    c.output.deviation W ≤
      W + varianceConst*((3/logN n^12)*W^2+9*(logN n+1)*W) + 2*(1/logN n^12)*W^2 := by
  have hp : 0 ≤ W := hw ▸ sum_nonneg (s := univ) (fun x _ => c.nonneg x)
  refine (c.output.deviation_upper hp hm (h.second_bound hw)).trans ?_
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_right h.noise_le (sq_nonneg W)) le_rfl)
    varianceConst_pos.le)) le_rfl

end
end RandomGrid.Scan.Params
