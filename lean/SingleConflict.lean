import WitnessReset

/-! Permit at most one completed forbidden edge at an arriving vertex.
For triples, forcing a link endpoint uses up this single permission. -/
namespace Conditioning.Bridges
open Finset Real Decouple Stein Slices
noncomputable section
open scoped Classical
variable {α : Type*} [DecidableEq α] [Fintype α] {m K J B k S : ℕ}
variable {p a b c d t R δ A : ℝ}
variable (H : Finset (Finset α)) (r : Finset α → ℕ)
variable (G : Links α K) (w v : Score α)

def collisions (x : α) (s : Finset α) := H.filter (fun e => x ∈ e ∧ e ⊆ insert x s)

def singleScore : Score α where
  val x s := if (collisions H x s).card ≤ 1 then 1 else 0
  pos _ _ := by split <;> norm_num
  cap _ _ := by split <;> norm_num
  anti x := by
    intro s t h
    have he : collisions H x s ⊆ collisions H x t := by
      intro e he
      obtain ⟨ha,hx,hs⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨ha,hx,hs.trans (insert_subset_insert x h)⟩
    dsimp only
    split
    · rename_i ht
      rw [if_pos ((card_le_card he).trans ht)]
    split <;> norm_num

omit [Fintype α] in
theorem single_extends : ExtendsFree H (singleScore H) := by
  intro s x _ hf
  have he : collisions H x (insert x s) = ∅ := by
    apply eq_empty_of_forall_not_mem
    intro e he
    obtain ⟨ha,hx,hs⟩ := mem_filter.mp he
    rw [insert_idem] at hs
    exact (mem_sdiff.mp hf).2 (edge_sub H ha hs hx)
  simp [singleScore,he]

def neighbours (y z : α) :=
  univ.filter (fun x => y ≠ z ∧ y ≠ x ∧ z ≠ x ∧ ({y,z,x} : Finset α) ∈ H)

structure TripleSystem (K : ℕ) : Prop where
  size : ∀ e ∈ H, e.card = 3
  pos : 0 < K
  bound : ∀ y z, (neighbours H y z).card ≤ K

def tripleLinks (h : TripleSystem H K) : Links α K where
  nbr := neighbours H
  pos := h.pos
  size := h.bound
  symm y z x := by
    simp only [neighbours,mem_filter,mem_univ,true_and]
    rw [show ({y,z,x} : Finset α) = {y,x,z} by ext; simp; tauto]
    exact ⟨fun ⟨a,b,c,d⟩ => ⟨b,a,c.symm,d⟩, fun ⟨a,b,c,d⟩ => ⟨b,a,c.symm,d⟩⟩
  empty y := by simp [neighbours]

theorem triple_legal (h : TripleSystem H K) (x : α) : Legal H {x} := by
  intro e he hs
  have := card_le_card hs
  rw [h.size _ he,card_singleton] at this
  omega

theorem triple_detect (h : TripleSystem H K) : Detects H (tripleLinks H h) w := by
  intro s x hx _ y hy
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hy
  obtain ⟨hs,hn⟩ := mem_sdiff.mp ha
  have hxy : x ≠ y := by rintro rfl; contradiction
  have hh : y ∈ core H (insert x s) := by
    by_contra h'
    exact hb (mem_sdiff.mpr ⟨mem_insert_of_mem hs,h'⟩)
  obtain ⟨_,e,he,ht,hy'⟩ := mem_filter.mp hh
  have hx' : x ∈ e := by
    by_contra h'
    exact hn (edge_sub H he (fun z hz => (mem_insert.mp (ht hz)).resolve_left
      (by rintro rfl; contradiction)) hy')
  obtain ⟨z,hz,hzx,hzy⟩ : ∃ z ∈ e, z ≠ x ∧ z ≠ y := by
    by_contra! h'
    have ha' : e ⊆ {x,y} := by
      intro z hz
      by_cases hh : z = x
      · simp [hh]
      simp [h' z hz hh]
    have := card_le_card ha'
    rw [h.size _ he,card_pair hxy] at this
    omega
  have heq : ({y,x,z} : Finset α) = e := by
    apply eq_of_subset_of_card_le (by simp [insert_subset_iff,hy',hx',hz])
    rw [h.size _ he,card_insert_of_not_mem (by simp [hxy.symm,hzy.symm]),card_pair hzx.symm]
  exact ⟨z,mem_inter.mpr ⟨(mem_insert.mp (ht hz)).resolve_left hzx,
    mem_filter.mpr ⟨mem_univ _,hxy.symm,hzy.symm,hzx.symm,heq.symm ▸ he⟩⟩⟩

theorem triple_reset (h : TripleSystem H K) :
    Resets (tripleLinks H h) (singleScore H) (freeWeight H univ) := by
  intro s y hy z hz x hx
  obtain ⟨_,_,hyx,_,he⟩ := mem_filter.mp hx
  have hh : ({y,z,x} : Finset α) ∈ collisions H x (insert x (insert y s)) := by
    apply mem_filter.mpr
    exact ⟨he,by simp, by simp [insert_subset_iff,hz]⟩
  change (if _ then (1:ℝ) else 0) ≤ _
  split
  · rename_i hu
    have hi : x ∈ iso H (insert x (insert x s)) := by
      rw [insert_idem]
      refine mem_sdiff.mpr ⟨mem_insert_self ..,?_⟩
      intro hcore
      obtain ⟨_,e,ha,hb,hc⟩ := mem_filter.mp hcore
      have hm : e ∈ collisions H x (insert x (insert y s)) :=
        mem_filter.mpr ⟨ha,hc,hb.trans (by rw [insert_idem]; exact insert_subset_insert x (subset_insert ..))⟩
      have hy' : y ∈ e := by rw [card_le_one.mp hu e hm _ hh]; simp
      exact hy ((mem_insert.mp (hb hy')).resolve_left hyx)
    rw [insert_idem] at hi
    simp [freeWeight,hi]
  exact (freeWeight H univ).pos ..

end
end Conditioning.Bridges
