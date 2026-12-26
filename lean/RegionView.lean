import HereditaryMoves

/-! Concrete axes for the rank and any family of disjoint regions. -/
namespace Conditioning.Bridges
open Finset Real Stein Slices Decouple
noncomputable section
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

def axes (ι : Type*) [DecidableEq ι] : Action ι (ι → ℕ) where
  go i a x j := x j + if i = j then a else 0
  zero i x := by funext j; simp
  add i a b x := by funext j; by_cases h : i = j <;> simp [h]; omega
  commute i j a b x := by funext l; dsimp only; omega

def axis (i : ι) : Coordinate (axes ι) i where
  N x := x i
  set x k j := if i = j then k else x j
  slow := by
    intro j k x
    by_cases h : j = i <;> simp [axes,h]
  read x := by funext j; by_cases h : i = j <;> simp [h]
  inc x := by simp [axes]
  keep x := by funext k j; by_cases h : i = j <;> simp [h,axes]

variable (U : ι → Finset α)
def tally (k : ℕ) (s : Finset α) : Option ι → ℕ
  | none => k
  | some i => (U i ∩ s).card

def Separate := ∀ i j, i ≠ j → Disjoint (U i) (U j)
def directions (l : List ι) := l.map some

omit [DecidableEq ι] in
theorem keep_tally {s : Finset α} {x : α} {i : ι} (hx : x ∉ U i) :
    U i ∩ insert x s = U i ∩ s := by
  ext y
  by_cases hy : y = x <;> simp [hy,hx]

theorem tally_insert (h : Separate U) {s : Finset α} {x : α} (hx : x ∉ s)
    {i : ι} (hi : x ∈ U i) (k : ℕ) :
    tally U k (insert x s) = (axes (Option ι)).go (some i) 1 (tally U k s) := by
  funext j
  cases j with
  | none => simp [tally,axes]
  | some j =>
    by_cases he : i = j
    · subst j
      have hh : U i ∩ insert x s = insert x (U i ∩ s) := by
        ext y
        by_cases hy : y = x <;> simp [hy,hi]
      simp [tally,axes,hh,card_insert_of_not_mem (show x ∉ U i ∩ s from
        fun h' => hx (mem_inter.mp h').2)]
    have hn := disjoint_left.mp (h i j he) hi
    simp [tally,axes,he,keep_tally U hn]

theorem tally_display (h : Separate U) (l : List ι) (hl : ∀ i, i ∈ l) :
    Display (tally U) (axes (Option ι)) none (directions l) := by
  constructor
  · intro k s
    funext i
    cases i <;> simp [axes,tally]
  intro k s x hx
  by_cases hi : ∃ i, x ∈ U i
  · obtain ⟨i,hi⟩ := hi
    exact Or.inr ⟨some i,List.mem_map.mpr ⟨i,hl i,rfl⟩,tally_insert U h hx hi k⟩
  push_neg at hi
  left
  funext i
  cases i with
  | none => rfl
  | some j => exact congrArg Finset.card (keep_tally U (hi j))

variable (H : Finset (Finset α)) (r : Finset α → ℕ)

theorem tally_counts (i : ι) :
    Counts (observe H r (tally U)) (freeWeight H (U i)) (axis (some i)) :=
  fun _ => (free_in H (U i) _).symm

theorem tally_free (hr : RankOf H r) (h : Separate U) (i : ι) :
    ExactStep (observe H r (tally U)) (freeWeight H (U i))
      (fun x => (axes (Option ι)).go (some i) 1 ((axes (Option ι)).go none 1 x)) := by
  intro s x hx hs
  have hh : x ∈ U i ∧ x ∈ iso H (insert x s) := by
    by_contra hn
    simp [freeWeight,hn] at hs
  have hn : x ∉ iso H s := fun he => hx (mem_sdiff.mp he).1
  rw [observe,observe,insert_iso H hh.2,rank_free H r hr hx hh.2,tally_insert U h hn hh.1]
  congr 1
  funext j
  cases j <;> simp [tally,axes]

variable [Fintype α] {p d e : ℝ} {m : ℕ}

def tallyChannel (hr : RankOf H r) (h : Separate U) (i : ι)
    (hp : 0 < (freeWeight H (U i)).total p)
    (hd : sourceCost (freeWeight H (U i)) m p ≤ (freeWeight H (U i)).total p * d)
    (he : targetCost (freeWeight H (U i)) m p ≤ (freeWeight H (U i)).total p * e) :
    Channel (observe H r (tally U)) (axes (Option ι)) none (some i) m p d e :=
  ⟨axis (some i),freeWeight H (U i),hp,tally_counts U H r i,tally_free U H r hr h i,hd,he⟩

end
end Conditioning.Bridges
