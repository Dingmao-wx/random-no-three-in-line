import SlicePadding

/-! Arbitrary rooted avoidance events on the original set of sampled vertices. -/
namespace SliceLaw
open Finset SliceTree
noncomputable section
open scoped Classical
variable {α β : Type*} [DecidableEq α] [Fintype β]

def observe (A : β → Finset α) (W : β → Finset (Finset α)) (S : Finset α) : Finset β :=
  univ.filter (fun i => A i ⊆ S ∧ ∀ e ∈ W i, ¬ e ⊆ S)

/-- An absent root is represented by an impossible hitting condition. -/
def localW (A : β → Finset α) (W : β → Finset (Finset α)) (F : Finset α)
    (i : β) : Finset (Finset α) :=
  if A i ⊆ F then (W i).filter (· ⊆ F) else {∅}

omit [Fintype β] in
theorem local_rank (A : β → Finset α) (W : β → Finset (Finset α)) (F : Finset α)
    {r : ℕ} (hr : ∀ i, ∀ e ∈ W i, e.card ≤ r) :
    ∀ i, ∀ e ∈ localW A W F i, e.card ≤ r := by
  intro i e h
  unfold localW at h
  split at h
  · exact hr i e (mem_filter.mp h).1
  · rw [mem_singleton.mp h,card_empty]
    exact Nat.zero_le _

theorem restrict_labels (A : β → Finset α) (W : β → Finset (Finset α)) (F D : Finset α) :
    labels A (localW A W F) D = observe A W (F \ D) := by
  ext i
  rw [mem_labels,observe,mem_filter,and_iff_right (mem_univ i),Finset.subset_sdiff,Active]
  unfold localW
  split
  · rename_i ha
    constructor
    · rintro ⟨d,h⟩
      refine ⟨⟨ha,d⟩,?_⟩
      intro e he sub
      obtain ⟨v,dis⟩ := Finset.subset_sdiff.mp sub
      obtain ⟨x,hx,dx⟩ := h e (mem_filter.mpr ⟨he,v⟩)
      exact disjoint_left.mp dis hx dx
    · rintro ⟨⟨_,d⟩,b⟩
      refine ⟨d,?_⟩
      intro e he
      obtain ⟨m,v⟩ := mem_filter.mp he
      by_contra h
      apply b e m
      exact Finset.subset_sdiff.mpr ⟨v,disjoint_left.mpr fun x hx dx => h ⟨x,hx,dx⟩⟩
  · rename_i ha
    constructor
    · rintro ⟨_,h⟩
      obtain ⟨x,hx,_⟩ := h ∅ (mem_singleton_self _)
      simp at hx
    · exact fun h => (ha h.1.1).elim

variable [Fintype α]
def isolates (H : Finset (Finset α)) (S : Finset α) : Finset α :=
  S.filter (fun x => ∀ e ∈ H, x ∈ e → ¬ e ⊆ S)

def link (H : Finset (Finset α)) (x : α) : Finset (Finset α) :=
  (H.filter (x ∈ ·)).image (fun e => e.erase x)

omit [Fintype α] in
theorem link_rank (H : Finset (Finset α)) {r : ℕ} (hr : ∀ e ∈ H, e.card ≤ r+1) :
    ∀ x, ∀ e ∈ link H x, e.card ≤ r := by
  intro x e he
  obtain ⟨t,ht,rfl⟩ := mem_image.mp he
  obtain ⟨m,h⟩ := mem_filter.mp ht
  rw [card_erase_of_mem h]
  exact Nat.sub_le_iff_le_add.mpr (hr t m)

theorem observe_link (H : Finset (Finset α)) (S : Finset α) :
    observe (fun x => {x}) (link H) S = isolates H S := by
  ext x
  simp only [observe,isolates,mem_filter,mem_univ,true_and,singleton_subset_iff]
  constructor
  · rintro ⟨hx,h⟩
    exact ⟨hx,fun e he xe sub => h (e.erase x)
      (mem_image.mpr ⟨e,mem_filter.mpr ⟨he,xe⟩,rfl⟩) ((erase_subset _ _).trans sub)⟩
  · rintro ⟨hx,h⟩
    refine ⟨hx,?_⟩
    intro e he sub
    obtain ⟨t,ht,rfl⟩ := mem_image.mp he
    obtain ⟨m,z⟩ := mem_filter.mp ht
    apply h t m z
    simpa only [insert_erase z] using insert_subset hx sub

end
end SliceLaw
