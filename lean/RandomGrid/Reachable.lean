import RandomGrid.ScanProcess

/-! Reachability, order and persistence of recorded outcomes. -/
namespace RandomGrid.Scan.Params
open Finset
noncomputable section
open scoped Classical
variable {n : ℕ} (c : Params n)

inductive Reached : State n → Prop where
  | start : Reached (initial n)
  | advance {s : State n} {i : Point n} {b : Bool} (prev : Reached s)
      (fresh : i ∉ s.past) (possible : b = true → 0 < c.probability i s) :
      Reached (c.next i s b)

structure Ready (l : List (Point n)) (s : State n) : Prop where
  state : c.Reached s
  order : l.Nodup
  todo : ∀ x, x ∈ l ↔ x ∉ s.past

variable {c} {l : List (Point n)} {s t : State n} {i x : Point n} {b : Bool}

theorem Ready.fresh (h : c.Ready (i::l) s) : i ∉ s.past :=
  (h.todo i).mp List.mem_cons_self

theorem Ready.advance (h : c.Ready (i::l) s) (hb : b = true → 0 < c.probability i s) :
    c.Ready l (c.next i s b) := by
  obtain ⟨hi,hl⟩ := List.nodup_cons.mp h.order
  refine ⟨h.state.advance h.fresh hb,hl,?_⟩
  intro x
  change x ∈ l ↔ x ∉ insert i s.past
  rw [mem_insert,not_or,← h.todo,List.mem_cons]
  by_cases he : x = i
  · simp [he,hi]
  · simp [he]

theorem stable (c : Params n) : c.process.Stable c.Ready := by
  constructor
  · intro i l s h _
    exact h.advance (b := false) (by simp)
  · intro i l s h hp
    exact h.advance (b := true) (fun _ => hp)

def order (n : ℕ) : List (Point n) := (univ : Finset (Point n)).toList

theorem ready (c : Params n) : c.Ready (order n) (initial n) :=
  ⟨.start,Finset.nodup_toList _,fun _ => by simp [order,initial]⟩

theorem Ready.all_past (h : c.Ready [] s) (x : Point n) : x ∈ s.past := by
  simpa using h.todo x

theorem Reached.wins_past (h : c.Reached s) : s.wins ⊆ s.past := by
  induction h with
  | start => exact Subset.rfl
  | @advance s i b _ _ _ ih =>
    cases b
    · exact ih.trans (subset_insert _ _)
    · change insert i s.wins ⊆ insert i s.past
      intro x hx
      exact mem_insert.mpr ((mem_insert.mp hx).imp_right (fun hy => ih hy))

theorem persist (h : c.Ready l s) (ht : c.process.Reach l s t) (hx : x ∈ s.past) :
    (x ∈ t.wins ↔ x ∈ s.wins) ∧ t.Z x = s.Z x ∧ t.trial x = s.trial x ∧
      ∀ d, t.reduced x d = s.reduced x d := by
  induction l generalizing s with
  | nil =>
    change t = s at ht
    subst t
    exact ⟨Iff.rfl,rfl,rfl,fun _ => rfl⟩
  | cons i l ih =>
    have hn : x ≠ i := fun he => h.fresh (he ▸ hx)
    have hc : ¬ c.changes s i x := fun hu => hu.2.1.1 hx
    have step (b : Bool) (hb : b = true → 0 < c.probability i s)
        (hu : c.process.Reach l (c.next i s b) t) :
        (x ∈ t.wins ↔ x ∈ s.wins) ∧ t.Z x = s.Z x ∧ t.trial x = s.trial x ∧
          ∀ d, t.reduced x d = s.reduced x d := by
      have hh := ih (h.advance hb) hu (mem_insert_of_mem hx)
      cases b <;> simpa [next,hc,hn] using hh
    rcases ht with ⟨_,hu⟩|⟨hp,hu⟩
    · exact step false (by simp) hu
    · exact step true (fun _ => hp) hu

theorem coding (h : c.Ready l s) :
    c.process.Coding State.wins State.score l s := by
  induction l generalizing s with
  | nil => trivial
  | cons i l ih =>
    rw [Process.Coding]
    refine ⟨fun _ => ⟨le_rfl,ih (h.advance (b := false) (by simp))⟩,
      fun hp => ⟨le_rfl,ih (h.advance (b := true) (fun _ => hp))⟩,?_⟩
    intro _ hp u v hu hv he
    have hl := (persist (h.advance (b := false) (by simp)) hu
      (x := i) (mem_insert_self _ _)).1
    have hr := (persist (h.advance (b := true) (fun _ => hp)) hv
      (x := i) (mem_insert_self _ _)).1
    rw [he] at hl
    exact h.fresh (h.state.wins_past (hl.mp (hr.mpr (mem_insert_self _ _))))

end
end RandomGrid.Scan.Params
