import RandomGrid.EdgeLine

/-! A marked trial can be charged to the counter Q only if its witness
was already successful before the trial. The rank condition ensures
this, including when the records are inspected after the scan. -/
namespace RandomGrid.Scan.Params
open Finset Real
noncomputable section
open scoped Classical
variable {n : ℕ} {c : Params n} {s : State n} {x u i k : Point n}
  {l : List (Point n)} {b : Bool}

def covered (c : Params n) (s : State n) (x u i : Point n) :=
  off x u i ∧ ht (joinDir u i) ≤ c.E ∧ ∃ j ∈ s.wins, prior x j i

def billed (c : Params n) (s : State n) (x u i : Point n) :=
  if c.covered s x u i then s.trial i else 0

theorem covered.exposed (h : c.covered s x u i) : c.exposed s x u i := by
  obtain ⟨ho,hl,j,hj,hp⟩ := h
  refine ⟨ho,Or.inr ⟨j,hj,hp.ne.2.1.symm,?_⟩,Or.inl hl⟩
  rw [← hp.directions.1]
  exact (joined x j).symm.trans hp.keys.symm

theorem Timed.covered_before (h : c.Timed (k::l) s)
    (he : i = k ∨ i ∈ s.past) (hc : c.covered (c.next k s b) x u i) :
    c.covered s x u i := by
  obtain ⟨ho,hl,j,hj,hp⟩ := hc
  have hn : j ≠ k := by
    intro he'
    have ht := hp.1
    rw [he',h.current] at ht
    rcases he with rfl|hi
    · exact ht.ne h.current.symm
    · exact (not_le_of_gt (h.before i hi)) ht.le
  refine ⟨ho,hl,j,?_,hp⟩
  cases b <;> simpa [next,hn] using hj

theorem Timed.billed_step (h : c.Timed (k::l) s) (x u : Point n) (b : Bool) (i : Point n) :
    c.billed (c.next k s b) x u i ≤ if i = k then
      (if c.exposed s x u k then c.probability k s else 0) else c.billed s x u i := by
  by_cases he : i = k
  · subst i
    rw [if_pos rfl,billed]
    split
    next hc =>
      rw [if_pos (h.covered_before (Or.inl rfl) hc).exposed]
      exact le_of_eq (if_pos rfl)
    next => split <;> first | exact (c.probability_cap _ _).1 | exact le_rfl
  rw [if_neg he,billed,billed]
  have ht : (c.next k s b).trial i = s.trial i := if_neg he
  rw [ht]
  split
  next hc =>
    by_cases hi : i ∈ s.past
    · rw [if_pos (h.covered_before (Or.inr hi) hc)]
    · simp [(h.state.unseen hi none).1]
  next => split <;> first | exact (h.state.record_nn _ none).1 | exact le_rfl

structure BillControl (c : Params n) (x u : Point n) (l : List (Point n)) (s : State n) :
    Prop extends c.Timed l s where
  paid_le : ∑ i, c.billed s x u i ≤ s.Q x u

theorem BillControl.advance (h : c.BillControl x u (k::l) s)
    (hb : b = true → 0 < c.probability k s) : c.BillControl x u l (c.next k s b) := by
  refine ⟨h.toTimed.advance hb,(sum_le_sum (fun i _ => h.toTimed.billed_step x u b i)).trans ?_⟩
  have he : c.billed s x u k = 0 := by simp [billed,(h.state.unseen h.fresh none).1]
  rw [sum_record _ _ _ _ he,if_pos (mem_univ _)]
  exact add_le_add h.paid_le le_rfl

theorem bill_bound (c : Params n) (x u : Point n)
    (ht : c.process.Reach (order n) (initial n) s) :
    ∑ i, c.billed s x u i ≤ 2*c.ρ := by
  have hh : c.process.Stable (c.BillControl x u) :=
    ⟨fun _ _ _ h _ => h.advance (b := false) (by simp),
      fun _ _ _ h hp => h.advance (b := true) (fun _ => hp)⟩
  have hi : c.BillControl x u (order n) (initial n) :=
    ⟨c.timed,by simp [billed,initial]⟩
  exact (hh.terminal hi ht).paid_le.trans ((c.reached_final ht).Q_cap x u)

end
end RandomGrid.Scan.Params
