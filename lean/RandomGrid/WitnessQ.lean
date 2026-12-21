import RandomGrid.Pencil
import RandomGrid.Recorded

/-! Replace past witnesses by final witnesses. This is an inequality:
a later success cannot invalidate a witness from a previous round. -/
namespace RandomGrid.Scan.Params
open Finset Real
noncomputable section
open scoped Classical
variable {n : ℕ} (c : Params n)

def witnessed (s : State n) (x i : Point n) : Prop :=
  ht (joinDir x i) ≤ c.E ∨
    ∃ j ∈ s.wins, j ≠ x ∧ j ≠ i ∧ key (joinDir x i) j = key (joinDir x i) i

def portion (s : State n) (x y i : Point n) :=
  if c.witnessed s x i ∧ c.witnessed s y i then s.trial i else 0

variable {c} {s : State n} {x y i : Point n} {b : Bool}

theorem wins_mono (c : Params n) (i : Point n) (s : State n) (b : Bool) :
    s.wins ⊆ (c.next i s b).wins := by
  cases b
  · exact Subset.rfl
  · exact subset_insert _ _

theorem witness_mono (h : c.witnessed s x y) : c.witnessed (c.next i s b) x y := by
  rcases h with h|⟨j,hj,hm⟩
  · exact Or.inl h
  · exact Or.inr ⟨j,c.wins_mono i s b hj,hm⟩

theorem marked_witness (hs : c.Reached s) (hi : i ∉ s.past)
    (h : c.marked s x i) : c.witnessed (c.next i s b) x i := by
  rcases h with h|⟨j,hj,he,hk⟩
  · exact Or.inl h
  · exact Or.inr ⟨j,c.wins_mono i s b hj,he,fun h => hi (h ▸ hs.wins_past hj),hk⟩

theorem Reached.portion_bounds (hs : c.Reached s) (x y i : Point n) :
    c.portion s x y i ∈ Set.Icc 0 c.β := by
  rw [portion]
  split
  · exact ⟨(hs.record_nn i none).1,(hs.record_cap i none).1⟩
  · exact ⟨le_rfl,c.beta.1⟩

theorem Reached.portion_change (hs : c.Reached s) (hi : i ∉ s.past) (b : Bool)
    (x y j : Point n) :
    c.portion s x y j +
      (if j = i ∧ c.exposed s x y i then c.probability i s else 0) ≤
      c.portion (c.next i s b) x y j := by
  by_cases he : j = i
  · subst j
    have hz : c.portion s x y i = 0 := by simp [portion,(hs.unseen hi none).1]
    rw [hz,zero_add]
    split
    next h =>
      have hx := marked_witness (b := b) hs hi h.2.2.1
      have hy := marked_witness (b := b) hs hi h.2.2.2
      rw [portion,if_pos ⟨hx,hy⟩]
      simp [next]
    next =>
      rw [portion]
      split
      · simpa [next] using (c.probability_cap i s).1
      · exact le_rfl
  · rw [if_neg (fun h => he h.1),add_zero,portion,portion]
    split_ifs with h h' h'
    · simp [next,he]
    · exact False.elim (h' ⟨witness_mono h.1,witness_mono h.2⟩)
    · simpa [next,he] using (hs.record_nn j none).1
    · exact le_rfl

theorem Reached.Q_witness (hs : c.Reached s) (x y : Point n) :
    s.Q x y ≤ ∑ i ∈ outside x y, c.portion s x y i := by
  induction hs with
  | start => simp [initial,portion]
  | @advance s i b hs hi _ ih =>
    have he : (∑ j ∈ outside x y,
        if j = i ∧ c.exposed s x y i then c.probability i s else 0) =
        if c.exposed s x y i then c.probability i s else 0 := by
      by_cases h : c.exposed s x y i
      · have hu : i ∈ outside x y := mem_filter.mpr ⟨mem_univ _,h.1⟩
        simp [h,hu]
      · simp [h]
    have hh := sum_le_sum (s := outside x y) (fun j _ => hs.portion_change hi b x y j)
    rw [sum_add_distrib,he] at hh
    exact le_trans (add_le_add ih le_rfl) hh

end
end RandomGrid.Scan.Params
