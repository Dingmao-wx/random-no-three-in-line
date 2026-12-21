import RandomGrid.MarkProduct

/-! Relate the persistent records to one deterministic ranking. -/
namespace RandomGrid.Scan.Params
open Real Finset
noncomputable section
open scoped Classical
variable {n : ℕ} {c : Params n} {l : List (Point n)} {s : State n}
  {i j x : Point n} {b : Bool}

def position {α : Type} [DecidableEq α] (l : List α) (x : α) := l.idxOf x

theorem pos_inj {α : Type} [DecidableEq α] {l : List α} {x y : α}
    (hx : x ∈ l) (hy : y ∈ l) : position l x = position l y ↔ x = y := List.idxOf_inj hx hy

@[simp] theorem pos_self {α : Type} [DecidableEq α] {l : List α} {x : α} :
    position (x::l) x = 0 := List.idxOf_cons_self

theorem pos_other {α : Type} [DecidableEq α] (l : List α) {x y : α} (h : x ≠ y) :
    position (x::l) y = position l y + 1 := List.idxOf_cons_ne l h

def scanRank (i : Point n) := position (order n) i

theorem rank_inj (n : ℕ) : Function.Injective (scanRank (n := n)) := by
  intro x y
  exact (pos_inj (l := order n) (x := x) (y := y)
    (by simp [order]) (by simp [order])).mp

structure Timed (c : Params n) (l : List (Point n)) (s : State n) : Prop extends c.Ready l s where
  before : ∀ j ∈ s.past, scanRank j < s.past.card
  after : ∀ j ∈ l, scanRank j = s.past.card + position l j

theorem timed (c : Params n) : c.Timed (order n) (initial n) :=
  ⟨c.ready,by simp [initial],by simp [initial,scanRank]⟩

theorem Timed.current (h : c.Timed (i::l) s) : scanRank i = s.past.card := by
  simpa using h.after i List.mem_cons_self

theorem Timed.advance (h : c.Timed (i::l) s) (hb : b = true → 0 < c.probability i s) :
    c.Timed l (c.next i s b) := by
  refine ⟨h.toReady.advance hb,?_,?_⟩
  · intro j hj
    simp only [next,card_insert_of_not_mem h.fresh] at hj ⊢
    rcases mem_insert.mp hj with rfl|hm
    · rw [h.current]; exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (h.before j hm)
  · intro j hj
    have hi : i ≠ j := fun he => (List.nodup_cons.mp h.order).1 (he ▸ hj)
    have he := h.after j (List.mem_cons_of_mem _ hj)
    rw [pos_other l hi] at he
    simp only [next,card_insert_of_not_mem h.fresh]
    omega

def prior (x j i : Point n) :=
  scanRank j < scanRank i ∧ scanRank i < scanRank x ∧ det j i x = 0

theorem Timed.witness (h : c.Timed (i::l) s) (hc : c.changes s i x) :
    ∃ j ∈ s.wins, prior x j i := by
  obtain ⟨j,hj,he⟩ := hc.2.2
  have ht := h.after x ((h.todo x).mpr hc.2.1.1)
  rw [pos_other l hc.1.symm] at ht
  refine ⟨j,hj,?_,?_,key_collinear he (he.trans (joined x i).symm)⟩
  · rw [h.current]
    exact h.before _ (h.state.wins_past hj)
  · rw [h.current,ht]
    omega

end
end RandomGrid.Scan.Params
