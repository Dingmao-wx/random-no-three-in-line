import RandomGrid.History

/-! Equation (6). Lean's log at zero is zero. The conclusion also
applies on the support of the tilted measure, where Z is positive. -/
namespace RandomGrid.Scan.Params
open Real Finset
noncomputable section
open scoped Classical
variable {n : ℕ} {c : Params n} {l : List (Point n)} {s : State n}
  {i x : Point n} {b : Bool}

structure RiskControl (c : Params n) (x : Point n) (l : List (Point n)) (s : State n) :
    Prop extends c.Timed l s where
  bounds : log (s.Z x) ∈ Set.Icc 0 ((1+2*c.β)*history s x)

theorem RiskControl.advance (h : c.RiskControl x (i::l) s)
    (hb : b = true → 0 < c.probability i s) :
    c.RiskControl x l (c.next i s b) := by
  have hh := mul_le_mul_of_nonneg_left (h.toTimed.history_step x b)
    (show 0 ≤ 1+2*c.β by linarith [c.beta.1])
  refine ⟨h.toTimed.advance hb,?_⟩
  change log (if c.changes s i x then s.Z x * update (c.probability i s) b else s.Z x)
    ∈ Set.Icc 0 _
  by_cases he : c.changes s i x
  · rw [if_pos he]
    rw [if_pos he,mul_add] at hh
    have ht := log_increment (c.probability_cap i s) c.beta.2
    have hu := (add_le_add h.bounds.2 ht.2).trans hh
    have hl := add_nonneg h.bounds.1 ht.1
    cases b
    · have hp : 0 < 1-c.probability i s := by linarith [(c.probability_small i s).2]
      change log (s.Z x * (1/(1-c.probability i s))) ∈ Set.Icc 0 _
      rw [log_mul he.2.1.2.2.2.1.ne' (by positivity)]
      exact ⟨hl,hu⟩
    · simp only [update,if_true,mul_zero,log_zero]
      exact ⟨le_rfl,hl.trans hu⟩
  · rw [if_neg he]
    rw [if_neg he,add_zero] at hh
    exact ⟨h.bounds.1,h.bounds.2.trans hh⟩

theorem risk_stable (c : Params n) (x : Point n) : c.process.Stable (c.RiskControl x) := by
  constructor
  · intro i l s h _
    exact h.advance (b := false) (by simp)
  · intro i l s h hp
    exact h.advance (b := true) (fun _ => hp)

theorem equation6 (c : Params n) (x : Point n)
    (hs : c.process.Reach (order n) (initial n) s) :
    log (s.Z x) ∈ Set.Icc 0 ((1+2*c.β)*history s x) := by
  have h : c.RiskControl x (order n) (initial n) :=
    ⟨c.timed,by simp [initial,history,paid]⟩
  exact ((c.risk_stable x).terminal h hs).bounds

end
end RandomGrid.Scan.Params
