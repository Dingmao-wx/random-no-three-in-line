import RandomGrid.Reachable

/-! The frozen weights are bounded nonnegative martingales. -/
namespace RandomGrid.Scan.Params
open Real Finset
noncomputable section
open scoped Classical
variable {n : ℕ} {c : Params n} {s : State n}

theorem Reached.weight_bounds (hs : c.Reached s) (x : Point n) :
    s.Z x ∈ Set.Icc 0 (2*c.T) := by
  induction hs with
  | start =>
    change (1:ℝ) ∈ Set.Icc 0 (2*c.T)
    exact ⟨zero_le_one,by linarith [c.threshold]⟩
  | @advance s i b _ _ _ ih =>
    change (if c.changes s i x then s.Z x * update (c.probability i s) b else s.Z x)
      ∈ Set.Icc 0 (2*c.T)
    split
    next h =>
      have hp := c.probability_small i s
      have ht : update (c.probability i s) b ≤ 2 := by
        unfold update
        split
        · norm_num
        rw [div_le_iff₀ (by linarith [hp.2])]
        linarith [hp.2]
      refine ⟨mul_nonneg ih.1 (update_nn hp b),?_⟩
      exact (mul_le_mul_of_nonneg_left ht ih.1).trans (by linarith [h.2.1.2.2.2.2])
    next => exact ih

theorem fair (c : Params n) (s : State n) (i x : Point n) :
    c.process.step i s (fun t => t.Z x) = s.Z x := by
  have hp : 0 < 1-c.probability i s := by linarith [(c.probability_small i s).2]
  by_cases h : c.changes s i x
  · simp only [Process.step,process,next,if_pos h,update,Bool.false_eq_true,if_false,if_true,
      mul_zero,add_zero]
    field_simp
  · simp only [Process.step,process,next,if_neg h]
    ring

abbrev expect (c : Params n) := c.process.run (order n) (initial n)

theorem weight_mean (c : Params n) (x : Point n) : c.expect (fun s => s.Z x) = 1 :=
  c.stable.martingale (fun _ t => t.Z x) c.ready (fun i _ t _ => c.fair t i x)

theorem tilt_total (c : Params n) (x : Point n) :
    c.expect (fun s => s.Z x * 1) = 1 := by simpa using c.weight_mean x

end
end RandomGrid.Scan.Params
