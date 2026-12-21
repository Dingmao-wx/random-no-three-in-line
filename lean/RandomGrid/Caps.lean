import RandomGrid.LineFactor

/-! Pathwise stopping caps (4), including the last overshoot. -/
namespace RandomGrid.Scan.Params
open Finset Real
noncomputable section
open scoped Classical
variable {n : ℕ} {c : Params n} {s : State n}

theorem Reached.S_cap (h : c.Reached s) (d : Dir n) (x : Point n) :
    s.S d x ≤ lineLoad c.u d x + c.τ + c.β := by
  induction h with
  | start => exact add_nonneg (add_nonneg (load_nn c.nonneg d x) c.tau) c.beta.1
  | @advance s i b h _ _ ih =>
    simp only [next]
    split
    · rcases (c.probability_cap i s).1.eq_or_lt with hz|hp
      · rwa [← hz,zero_div,add_zero]
      exact add_le_add (((c.probability_pos i s).mp hp).2.1.1 d x) (h.reduced_cost i d).2
    · rwa [add_zero]

theorem Reached.P_le (h : c.Reached s) (d : Dir n) (x : Point n) :
    s.P d x ≤ 2*s.S d x := by
  induction h with
  | start => simp [initial]
  | @advance s i b h _ _ ih =>
    simp only [next,mul_add]
    split
    · exact add_le_add ih (h.reduced_cost i d).1
    · simpa using ih

theorem Reached.P_cap (h : c.Reached s) (d : Dir n) (x : Point n) :
    s.P d x ≤ c.limit d x :=
  (h.P_le d x).trans (mul_le_mul_of_nonneg_left (h.S_cap d x) (by norm_num))

theorem Reached.Q_cap (h : c.Reached s) (x y : Point n) : s.Q x y ≤ 2*c.ρ := by
  induction h with
  | start => exact mul_nonneg (by norm_num) (c.beta.1.trans c.rho)
  | @advance s i b _ _ _ ih =>
    simp only [next]
    split
    · rcases (c.probability_cap i s).1.eq_or_lt with hz|hp
      · rwa [← hz,add_zero]
      have hs := ((c.probability_pos i s).mp hp).2.1.2 x y
      linarith [(c.probability_cap i s).2,c.rho]
    · rwa [add_zero]

theorem Reached.caps (h : c.Reached s) :
    (∀ d x, s.P d x ≤ c.limit d x) ∧ (∀ x y, s.Q x y ≤ 2*c.ρ) :=
  ⟨h.P_cap,h.Q_cap⟩

theorem Reached.S_nonneg (h : c.Reached s) (d : Dir n) (x : Point n) :
    0 ≤ s.S d x := by
  induction h with
  | start => exact le_rfl
  | @advance s i b h _ _ ih =>
    simp only [next]
    exact add_nonneg ih (ite_nonneg (div_nonneg (c.probability_cap i s).1 (h.F_nn _ _)) le_rfl)

end
end RandomGrid.Scan.Params
