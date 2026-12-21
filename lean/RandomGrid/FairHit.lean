import RandomGrid.MarkProduct
import RandomGrid.ScanLegal

/-! Conditional expectation at a site's own trial. The site weight is
frozen from this step onwards, including on skipped trials. -/
namespace RandomGrid.Scan.Params
open Real Finset
noncomputable section
open scoped Classical
variable {n : ℕ} {c : Params n} {s : State n} {x : Point n}

theorem Reached.fresh_hit (hs : c.Reached s) (hx : x ∉ s.past) : hit s x = 0 :=
  if_neg fun h => hx (hs.wins_past h)

theorem Reached.frozen_trial (hs : c.Reached s) (hx : x ∈ s.past) :
    s.trial x = c.u x*s.Z x ∨
      (s.trial x = 0 ∧ (¬c.safe s ∨ c.T ≤ s.Z x)) := by
  induction hs with
  | start => exact False.elim (not_mem_empty _ hx)
  | @advance s i b h hi _ ih =>
    rcases mem_insert.mp hx with he|hm
    · subst i
      have hh : ¬c.changes s x x := fun t => t.1 rfl
      have hz' : (c.next x s b).Z x = s.Z x := if_neg hh
      have ht' : (c.next x s b).trial x = c.probability x s := if_pos rfl
      rw [hz',ht']
      by_cases hl : c.live s x
      · exact Or.inl (if_pos hl)
      rw [show c.probability x s = 0 from if_neg hl]
      by_cases he : c.u x*s.Z x = 0
      · exact Or.inl he.symm
      have hu := lt_of_le_of_ne (c.nonneg x) (fun hh => he (by rw [← hh,zero_mul]))
      have hz := lt_of_le_of_ne (h.weight_bounds x).1 (fun hh => he (by rw [← hh,mul_zero]))
      refine Or.inr ⟨rfl,or_iff_not_imp_left.mpr ?_⟩
      intro ht
      exact le_of_not_gt (fun hlt => hl ⟨hi,safe_before (not_not.mp ht),hu,hz,hlt⟩)
    · have he : x ≠ i := fun e => hi (e ▸ hm)
      have hh : ¬c.changes s i x := fun t => t.2.1.1 hm
      have hz : (c.next i s b).Z x = s.Z x := if_neg hh
      have ht : (c.next i s b).trial x = s.trial x := if_neg he
      rw [hz,ht]
      exact (ih hm).imp_right fun h' => ⟨h'.1,h'.2.imp_left (fun hn hu => hn (safe_before hu))⟩

theorem frozen_bound (c : Params n) (x : Point n)
    (hs : c.process.Reach (order n) (initial n) s) :
    s.trial x ≤ c.u x*s.Z x := by
  have hh := c.stable.terminal c.ready hs
  rcases hh.state.frozen_trial (hh.all_past x) with he|he
  · exact he.le
  · rw [he.1]
    exact mul_nonneg (c.nonneg x) (hh.state.weight_bounds x).1

theorem fair_hit (c : Params n) (x : Point n) (f : ℝ → ℝ) :
    c.expect (fun t => hit t x * f (t.Z x)) = c.expect (fun t => t.trial x * f (t.Z x)) := by
  let V := fun (_ : List (Point n)) (t : State n) =>
    hit t x * f (t.Z x) - t.trial x * f (t.Z x)
  have hv : c.expect (V []) = V (order n) (initial n) := by
    apply c.stable.martingale V c.ready
    intro i l s h
    by_cases he : x = i
    · subst i
      have hh : ¬ c.changes s x x := fun ht => ht.1 rfl
      have hw : x ∉ s.wins := fun hx => h.fresh (h.state.wins_past hx)
      simp [V,Process.step,process,next,hit,hw,hh,(h.state.unseen h.fresh none).1]
      ring
    · by_cases hp : x ∈ s.past
      · have hh : ¬ c.changes s i x := fun ht => ht.2.1.1 hp
        simp [V,Process.step,process,next,hit,he,hh]
        ring
      · have hw : x ∉ s.wins := fun hx => hp (h.state.wins_past hx)
        simp [V,Process.step,process,next,hit,he,hw,(h.state.unseen hp none).1]
  unfold V expect at hv
  rw [Process.run_sub] at hv
  exact sub_eq_zero.mp (hv.trans (by simp [hit,initial]))

theorem expected_hit (c : Params n) (x : Point n) :
    c.expect (fun t => hit t x) = c.expect (fun t => t.trial x) := by
  simpa using c.fair_hit x (fun _ => 1)

theorem hit_upper (c : Params n) (x : Point n) :
    c.expect (fun t => hit t x) ≤ c.u x := by
  rw [expected_hit]
  refine le_trans (Process.run_mono (fun t ht => c.frozen_bound x ht)) ?_
  rw [Process.run_mul,← expect,weight_mean,mul_one]

end
end RandomGrid.Scan.Params
