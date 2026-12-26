import AuxiliaryMove

/-! For an independence number, detection of isolate losses already certifies the rank. -/
namespace Conditioning.Bridges
open Finset Real Decouple Stein Slices
noncomputable section
variable {α : Type*} [DecidableEq α] [Fintype α] {p : ℝ}
variable {m K : ℕ} (H : Finset (Finset α))
variable (r : Finset α → ℕ)

def RankOf : Prop := ∀ s, ∃ T, Best H s T ∧ T.card = r s

omit [Fintype α] [DecidableEq α] in
theorem rank_bound (hr : RankOf H r) {s T : Finset α} (ht : T ⊆ s) (hl : Legal H T) :
    T.card ≤ r s := by
  obtain ⟨U,hU,he⟩ := hr s
  exact (hU.2.2 T ht hl).trans_eq he

omit [Fintype α] [DecidableEq α] in
theorem rank_mono (hr : RankOf H r) : Monotone r := by
  intro s t hs
  obtain ⟨T,hT,he⟩ := hr s
  exact he.ge.trans (rank_bound H r hr (hT.1.trans hs) hT.2.1)

omit [Fintype α] in
theorem rank_delete (hr : RankOf H r) : Deletion (height r) := by
  refine ⟨fun _ => Nat.cast_nonneg _,fun s => ?_,fun s => ?_⟩
  · obtain ⟨T,hT,he⟩ := hr s
    exact Nat.cast_le.mpr (he.ge.trans (card_le_card hT.1))
  obtain ⟨T,hT,he⟩ := hr s
  have hx (x : α) : (T.card:ℝ) - (if x ∈ T then 1 else 0) ≤ height r (s.erase x) := by
    have ha : ((T.erase x).card:ℝ) ≤ height r (s.erase x) :=
      Nat.cast_le.mpr (rank_bound H r hr (erase_subset_erase x hT.1)
        (fun e h hs => hT.2.1 e h (hs.trans (erase_subset ..))))
    split
    · rename_i hh
      have hz : ((T.erase x).card:ℝ)+1 = T.card := by exact_mod_cast card_erase_add_one hh
      linarith
    · rename_i hh
      simpa [erase_eq_of_not_mem hh] using ha
  refine le_trans ?_ (sum_le_sum (fun x _ => hx x))
  rw [sum_sub_distrib,← sum_filter,show s.filter (fun x => x ∈ T) = T by
    ext; simp only [mem_filter]; exact ⟨And.right,fun hx => ⟨hT.1 hx,hx⟩⟩,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,he,height]
  exact le_of_eq (by ring)

omit [Fintype α] in
theorem rank_unit (hr : RankOf H r) : UnitRank r := by
  intro s x
  obtain ⟨T,hT,he⟩ := hr (insert x s)
  have hs : T.erase x ⊆ s := fun y hy =>
    (mem_insert.mp (hT.1 (mem_erase.mp hy).2)).resolve_left (mem_erase.mp hy).1
  have hb := rank_bound H r hr hs (fun e h ht => hT.2.1 e h (ht.trans (erase_subset ..)))
  have hl := rank_mono H r hr (subset_insert x s)
  by_cases hx : x ∈ T
  · have := card_erase_add_one hx
    omega
  rw [erase_eq_of_not_mem hx] at hb
  omega

omit [Fintype α] in
theorem blocked_site (hr : RankOf H r) {s T : Finset α} {x : α}
    (hx : x ∉ s) (hT : Best H s T) (he : T.card = r s)
    (hb : r (insert x s) = r s) :
    ∃ e ∈ H, e ⊆ insert x T ∧ x ∈ e := by
  by_contra! h
  have hl : Legal H (insert x T) := fun e h₁ h₂ => hT.2.1 e h₁ fun y hy =>
    (mem_insert.mp (h₂ hy)).resolve_left fun hh => h e h₁ h₂ (hh ▸ hy)
  have hh := rank_bound H r hr (insert_subset_insert x hT.1) hl
  rw [card_insert_of_not_mem (fun ht => hx (hT.1 ht)),he,hb] at hh
  omega

omit [Fintype α] in
theorem rank_free (hr : RankOf H r) {s : Finset α} {x : α}
    (hx : x ∉ s) (hf : x ∈ iso H (insert x s)) : r (insert x s) = r s + 1 := by
  refine (rank_unit H r hr s x).resolve_left fun hb => ?_
  obtain ⟨T,hT,he⟩ := hr s
  obtain ⟨e,ha,hs,hx'⟩ := blocked_site H r hr hx hT he hb
  exact (mem_sdiff.mp hf).2 (edge_sub H ha (hs.trans (insert_subset_insert x hT.1)) hx')

omit [Fintype α] in
theorem detect_certifies (hr : RankOf H r) (hl : ∀ x, Legal H {x})
    (G : Links α K) (w : Score α) (hd : Detects H G w) :
    Certified G w r := by
  refine ⟨rank_unit H r hr,fun s => ?_⟩
  obtain ⟨T,hT,he⟩ := hr s
  refine ⟨T,hT.1,he,fun x hx hw hb => ?_⟩
  obtain ⟨e,ha,hs,_⟩ := blocked_site H r hr hx hT he hb
  obtain ⟨y,hy,hy'⟩ : ∃ y ∈ e, y ≠ x := by
    by_contra! h
    exact hl x e ha (fun y he => mem_singleton.mpr (h y he))
  have ht := (mem_insert.mp (hs hy)).resolve_left hy'
  have h₁ : y ∈ removed H T x := by
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ht,?_⟩,fun h =>
      (mem_sdiff.mp h).2 (edge_sub H ha hs hy)⟩
    intro h
    obtain ⟨_,b,ha',hb',_⟩ := mem_filter.mp h
    exact hT.2.1 b ha' hb'
  obtain ⟨z,hz⟩ := hd T x (fun h => hx (hT.1 h))
    (hw.trans_le (w.anti x (insert_subset_insert x hT.1))) y h₁
  exact ⟨y,ht,z,mem_inter.mpr ⟨hT.1 (mem_inter.mp hz).1,(mem_inter.mp hz).2⟩⟩

end
end Conditioning.Bridges
