import ScoreObservation
import OptimumJoint

/-! Release every line with at most K other sites. -/
namespace Conditioning.Square
open Finset Real Filter Topology RandomGrid RandomGrid.Scan Decouple Stein
noncomputable section
open scoped Classical
variable {n : ℕ} {p c C d μ : ℝ} {x y : Point n} (K : ℕ)

def longLines (x : Point n) := (linesAt x).filter (fun L => K < L.card)
def shortLines (x : Point n) := (linesAt x).filter (fun L => ¬ K < L.card)
def longTest (x : Point n) := test (Capped (longLines K x))

theorem long_anti (x : Point n) : Antitone (longTest K x) := by
  intro s t h
  by_cases ht : Capped (longLines K x) t
  · have hs : Capped (longLines K x) s := fun L hL =>
      (card_le_card (inter_subset_inter_right h)).trans (ht L hL)
    simp [longTest,test,hs,ht]
  · rw [longTest,test,if_neg ht]
    exact test_pos ..

theorem long_support (x : Point n) : Supports (longTest K x) (anchors x) := by
  apply support_of_loss (test_pos _)
  intro y s h
  have hs : Capped (longLines K x) s := by
    refine Classical.byContradiction fun he => ?_
    rw [test,if_neg he] at h
    exact (not_lt.mpr (test_pos ..)) h
  have ht : ¬ Capped (longLines K x) (insert y s) := by
    intro he
    simp [put,longTest,test,he,hs] at h
  unfold Capped at ht
  push_neg at ht
  obtain ⟨L,hL,hl⟩ := ht
  have hy : y ∈ L := by
    refine Classical.byContradiction fun he => ?_
    rw [show insert y s ∩ L = s ∩ L by ext z; by_cases h : z = y <;> simp [h,he]] at hl
    exact (not_lt.mpr (hs L hL)) hl
  have hn : y ≠ x := by
    obtain ⟨w,_,rfl⟩ := mem_image.mp (mem_filter.mp hL).1
    exact (on_line.mp hy).1
  have hz : ∃ z ∈ s ∩ L, z ≠ y := by
    refine Classical.byContradiction fun he => ?_
    push_neg at he
    apply (not_le.mpr hl)
    apply card_le_one.mpr
    have h₁ (z : Point n) (h : z ∈ insert y s ∩ L) : z = y :=
      (mem_insert.mp (mem_inter.mp h).1).elim id (fun h' => he z (mem_inter.mpr ⟨h',(mem_inter.mp h).2⟩))
    exact fun a ha b hb => (h₁ a ha).trans (h₁ b hb).symm
  obtain ⟨z,hz,hzy⟩ := hz
  obtain ⟨hzs,hzL⟩ := mem_inter.mp hz
  rw [line_unique (mem_filter.mp hL).1 hy] at hzL
  have haz : z ∈ adjacent x y := by rw [adjacent,if_neg hn.symm]; exact mem_erase.mpr ⟨hzy,hzL⟩
  exact ⟨_,mem_image_of_mem _ haz,singleton_subset_iff.mpr hzs⟩

def longScore (n : ℕ) : Score (Point n) where
  val := longTest K
  pos _ := test_pos _
  cap x s := by unfold longTest test; split <;> norm_num
  anti := long_anti K

theorem long_fixed (x : Point n) (s : Finset (Point n)) :
    longTest K x (insert x s) = longTest K x s := by
  have he : Capped (longLines K x) (insert x s) ↔ Capped (longLines K x) s := by
    apply capped_congr
    intro L hl
    obtain ⟨y,_,rfl⟩ := mem_image.mp (mem_filter.mp hl).1
    ext z
    by_cases hz : z = x <;> simp [hz]
  simp [longTest,test,he]

theorem long_mass (p : ℝ) (x : Point n) :
    avg p univ (longTest K x) = ∏ L ∈ longLines K x, factor p L.card := by
  let F := longLines K x
  let U := F.biUnion id
  have hd : Disjoint (univ \ U) U := sdiff_disjoint
  have ht := split_mass p hd (fun _ => True) (Capped F) (Capped F) (by
    intro u hu v _
    rw [true_and]
    apply capped_congr
    intro L hL
    have hl : Disjoint u L := (hd.mono_left hu).mono_right
      (fun z hz => mem_biUnion.mpr ⟨L,hL,hz⟩)
    rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp hl,empty_union])
  have he : (∑ s ∈ (univ \ U).powerset.filter (fun _ => True), bernWeight (univ \ U) p s) = 1 := by
    simpa [avg] using avg_const p 1 (univ \ U)
  have hf : ∀ L ∈ F, ∀ B ∈ F, L ≠ B → Disjoint L B :=
    fun L hl B hb => (partition x).2 L (mem_filter.mp hl).1 B (mem_filter.mp hb).1
  rw [sdiff_union_of_subset (subset_univ U),he,one_mul,cap_mass p F hf] at ht
  exact (prob_sum p univ (Capped F)).trans ht

end
end Conditioning.Square
