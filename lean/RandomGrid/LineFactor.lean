import RandomGrid.ScanLegal
import RandomGrid.Freeze

/-! Reciprocal of a line multiplier before a contributing trial.
The assertion is only needed at live sites, even though the line
counters continue to exist after saturation. -/
namespace RandomGrid.Scan.Params
open Finset Real
noncomputable section
open scoped Classical
variable {n : ℕ} {c : Params n} {s : State n} {x y : Point n} {d : Dir n}

theorem Reached.F_nn (h : c.Reached s) (d : Dir n) (x : Point n) : 0 ≤ s.F d x := by
  induction h with
  | start => exact zero_le_one
  | @advance s i b _ _ _ ih =>
    simp only [next]
    split
    · exact mul_nonneg ih (update_nn (c.probability_small i s) b)
    · exact ih

theorem Reached.F_eq (h : c.Reached s) (he : key d x = key d y) :
    s.F d x = s.F d y := by
  induction h with
  | start => rfl
  | advance _ _ _ ih => simp only [next,he,ih]

theorem Reached.reciprocal (h : c.Reached s) (hx : c.live s x) (d : Dir n) :
    1 ≤ s.F d x ∧ 1-s.S d x ≤ 1/s.F d x := by
  induction h with
  | start => simp [initial]
  | @advance s i b h _ _ ih =>
    obtain ⟨hf,hs⟩ := ih (live_before hx)
    have hf' : 0 < s.F d x := zero_lt_one.trans_le hf
    have hp := c.probability_small i s
    by_cases he : key d i = key d x
    · have he' := h.F_eq he
      by_cases ho : occupied s d i
      · have hn : x ≠ i := fun hh => hx.1 (mem_insert.mpr (Or.inl hh))
        have hb : b = false := by
          cases b
          · rfl
          · exact False.elim (no_prior hx (by rw [join_eq hn he.symm]; exact ho))
        have hu : 0 < 1-c.probability i s := by linarith [hp.2]
        simp only [next,he,he',ho,hb,true_and,if_true,update,Bool.false_eq_true,if_false]
        constructor
        · rw [mul_one_div,le_div_iff₀ hu]
          linarith [hp.1]
        · have hh : 1/(s.F d x * (1/(1-c.probability i s))) =
              1/s.F d x - c.probability i s/s.F d x := by
            field_simp
          rw [hh]
          linarith
      · simp only [next,he,he',ho,and_false,if_false,if_true]
        exact ⟨hf,by linarith [div_nonneg hp.1 hf'.le]⟩
    · simp only [next,he,false_and,if_false,add_zero]
      exact ⟨hf,hs⟩

theorem Reached.reduced_cost (h : c.Reached s) (i : Point n) (d : Dir n) :
    c.probability i s ≤ 2*(c.probability i s/s.F d i) ∧
      c.probability i s/s.F d i ≤ c.β := by
  rcases (c.probability_cap i s).1.eq_or_lt with hz|hp
  · rw [← hz,zero_div,mul_zero]
    exact ⟨le_rfl,c.beta.1⟩
  have hi := (c.probability_pos i s).mp hp
  obtain ⟨hf,hs⟩ := h.reciprocal hi d
  have hr : 1/2 ≤ 1/s.F d i := by linarith [hi.2.1.1 d i,c.load d i]
  have he := mul_le_mul_of_nonneg_left hr hp.le
  rw [mul_one_div,mul_one_div] at he
  exact ⟨by linarith,(div_le_self hp.le hf).trans (c.probability_cap i s).2⟩

end
end RandomGrid.Scan.Params
