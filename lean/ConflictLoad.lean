import SingleConflict

/-! Charge every weighted conflict to its old vertices. The size of an edge
can vary, and no graph on the remaining vertices is required. -/
namespace Conditioning.Bridges
open Finset Real Decouple Stein Slices
noncomputable section
open scoped Classical
variable {α : Type*} [DecidableEq α] [Fintype α] {m K J B k S : ℕ}
variable {p a b c d t R δ A : ℝ}
variable (H : Finset (Finset α)) (r : Finset α → ℕ)
variable (w : Score α)
variable {U : List (Finset α)} {F : Finset α} {f : ℕ → List ℕ → ℝ}

def touches (s : Finset α) (x y : α) := ∃ e ∈ H, e ⊆ insert x s ∧ x ∈ e ∧ y ∈ e

def charge (s : Finset α) (x y : α) : ℝ :=
  if touches H s x y then w.val x (insert x s) else 0

def conflictLoad (s : Finset α) (y : α) :=
  ∑ x ∈ univ \ s, charge H w s x y

def loadEnergy (s : Finset α) := ∑ y ∈ s, conflictLoad H w s y ^ 2

omit [Fintype α] in
theorem charge_nonneg (s : Finset α) (x y : α) : 0 ≤ charge H w s x y := by
  unfold charge
  split
  · exact w.pos ..
  exact le_rfl

omit [Fintype α] in
theorem removed_touches {s : Finset α} {x y : α} (hy : y ∈ removed H s x) :
    touches H s x y := by
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hy
  obtain ⟨hs,hn⟩ := mem_sdiff.mp ha
  have hh : y ∈ core H (insert x s) := by
    by_contra h
    exact hb (mem_sdiff.mpr ⟨mem_insert_of_mem hs,h⟩)
  obtain ⟨_,e,he,ht,hy'⟩ := mem_filter.mp hh
  refine ⟨e,he,ht,?_,hy'⟩
  by_contra hx
  exact hn (edge_sub H he (fun z hz => (mem_insert.mp (ht hz)).resolve_left
    (by rintro rfl; contradiction)) hy')

omit [Fintype α] in
theorem restore_after_delete {s : Finset α} {x y : α} (hx : x ∉ s) (hy : y ∈ s)
    (ht : touches H s x y) (hw : 0 < (singleScore H).val x (insert x s)) :
    x ∈ iso H (insert x (s.erase y)) := by
  have hu : (collisions H x (insert x s)).card ≤ 1 := by
    by_contra h
    simp [singleScore,h] at hw
  obtain ⟨e,he,hs,hxe,hye⟩ := ht
  have ha : e ∈ collisions H x (insert x s) := mem_filter.mpr ⟨he,hxe,by rwa [insert_idem]⟩
  refine mem_sdiff.mpr ⟨mem_insert_self ..,?_⟩
  intro hh
  obtain ⟨_,b,hb,hb',hxb⟩ := mem_filter.mp hh
  have hc : b ∈ collisions H x (insert x s) := mem_filter.mpr
    ⟨hb,hxb,by rw [insert_idem]; exact hb'.trans (insert_subset_insert x (erase_subset ..))⟩
  have hyb : y ∈ b := by rw [card_le_one.mp hu b hc _ ha]; exact hye
  exact (not_mem_erase y s) ((mem_insert.mp (hb' hyb)).resolve_left
    (by rintro rfl; contradiction))

theorem charge_failure (hr : RankOf H r) (hl : ∀ x, Legal H {x}) (s : Finset α) :
    ∃ T ⊆ s, T.card = r s ∧ failure r w s ≤ ∑ y ∈ T, conflictLoad H w s y := by
  obtain ⟨T,hT,he⟩ := hr s
  refine ⟨T,hT.1,he,?_⟩
  rw [failure]
  unfold conflictLoad
  rw [sum_comm (s := T)]
  apply sum_le_sum
  intro x hx
  rcases rank_unit H r hr s x with hf|hf
  · obtain ⟨e,ha,hs,hxe⟩ := blocked_site H r hr (mem_sdiff.mp hx).2 hT he hf
    obtain ⟨y,hy,hy'⟩ : ∃ y ∈ e, y ≠ x := by
      by_contra! h
      exact hl x e ha (fun y hy => mem_singleton.mpr (h y hy))
    have ht := (mem_insert.mp (hs hy)).resolve_left hy'
    have hh : touches H s x y := ⟨e,ha,hs.trans (insert_subset_insert x hT.1),hxe,hy⟩
    refine le_trans ?_ (single_le_sum (f := charge H w s x)
      (fun y _ => charge_nonneg H w s x y) ht)
    simp [height,hf,charge,hh]
  simp only [height,hf,sub_self,abs_zero,mul_zero]
  exact sum_nonneg (fun y _ => charge_nonneg H w s x y)

theorem charge_damage (s : Finset α) :
    damage H w s ≤ ∑ y ∈ iso H s, conflictLoad H w s y := by
  unfold damage conflictLoad
  rw [sum_comm (s := iso H s)]
  apply sum_le_sum
  intro x _
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show removed H s x ⊆ iso H s from sdiff_subset) (fun y _ _ => charge_nonneg H w s x y))
  exact sum_le_sum fun y hy => by rw [charge,if_pos (removed_touches H hy)]

end
end Conditioning.Bridges
