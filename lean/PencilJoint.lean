import ForcedComparison
import IsolationBounds

/-! Multiplicative comparison for any set of prescribed isolated grid points. -/
namespace Conditioning.Square
open Finset Real RandomGrid Decouple
noncomputable section
open scoped Classical

variable {n : ℕ} {x y z : Point n} {I s : Finset (Point n)} {p : ℝ}

def adjacent (x y : Point n) :=
  if x = y then ∅ else (punctured x y).erase y

theorem adjacent_iff : z ∈ adjacent x y ↔
    y ≠ x ∧ z ≠ x ∧ z ≠ y ∧ det x y z = 0 := by
  by_cases h : x = y
  · subst y; simp [adjacent]
  · simp [adjacent,h,Ne.symm h,and_left_comm,and_assoc]

def anchors (x y : Point n) := (adjacent x y).image (fun z => ({z} : Finset (Point n)))

def pencil (x : Point n) := test (Capped (linesAt x))

theorem pencil_anti (x : Point n) : Antitone (pencil x) := by
  intro s t h
  by_cases ht : Capped (linesAt x) t
  · have hs : Capped (linesAt x) s := fun L hL =>
      (card_le_card (inter_subset_inter_right h)).trans (ht L hL)
    simp [pencil,test,hs,ht]
  · rw [pencil,test,if_neg ht]
    exact test_pos ..

theorem pencil_support (x : Point n) : Supports (pencil x) (anchors x) := by
  apply support_of_loss (test_pos _)
  intro y s h
  have hs : Capped (linesAt x) s := by
    refine Classical.byContradiction fun he => ?_
    rw [test,if_neg he] at h
    exact (not_lt.mpr (test_pos ..)) h
  have ht : ¬ Capped (linesAt x) (insert y s) := by
    intro he
    simp [put,pencil,test,he,hs] at h
  unfold Capped at ht
  push_neg at ht
  obtain ⟨L,hL,hl⟩ := ht
  have hy : y ∈ L := by
    refine Classical.byContradiction fun he => ?_
    rw [show insert y s ∩ L = s ∩ L by ext z; by_cases h : z = y <;> simp [h,he]] at hl
    exact (not_lt.mpr (hs L hL)) hl
  have hn : y ≠ x := by
    obtain ⟨w,_,rfl⟩ := mem_image.mp hL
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
  rw [line_unique hL hy] at hzL
  have haz : z ∈ adjacent x y := by rw [adjacent,if_neg hn.symm]; exact mem_erase.mpr ⟨hzy,hzL⟩
  exact ⟨_,mem_image_of_mem _ haz,singleton_subset_iff.mpr hzs⟩

theorem marked_pencils (I : Finset (Point n)) :
    mark I (fun s => ∏ x ∈ I, pencil x s) = test (fun s => I ⊆ iso (triples n) s) := by
  funext s
  have he : I ⊆ iso (triples n) s ↔ I ⊆ s ∧ ∀ x ∈ I, Capped (linesAt x) s := by
    simp only [subset_iff,iso_iff,forall_and]
  unfold mark pencil
  dsimp only
  rw [← all_test I (fun x => Capped (linesAt x)) s]
  simp only [test,he,ite_and]
  split_ifs <;> rfl

theorem pencil_mean (hp : 0 < p) (x : Point n) :
    avg p univ (pencil x) = siteProduct x p := by
  have h := force_one (mem_univ x) p (pencil x)
  have he : put x (pencil x) = pencil x := by funext s; simp [put,pencil,test,cap_insert]
  have hh : mark {x} (pencil x) = test (fun s => x ∈ iso (triples n) s) := by
    simpa only [prod_singleton,singleton_subset_iff] using marked_pencils ({x} : Finset _)
  rw [he,hh] at h
  change prob p univ (fun s => x ∈ iso (triples n) s) = _ at h
  rw [prob_sum,site_mass] at h
  exact mul_left_cancel₀ hp.ne' h.symm

def joining (I : Finset (Point n)) :=
  I.biUnion fun x => (I.erase x).biUnion (adjacent x)

theorem pencil_clear (hI : RandomGrid.Legal I) (hx : x ∈ I) (hs : Disjoint (joining I) s)
    (h : Capped (linesAt x) s) : Capped (linesAt x) (I ∪ s) := by
  intro L hL
  by_cases he : ∃ y ∈ I, y ∈ L
  · obtain ⟨y,hy,hyL⟩ := he
    have heq := line_unique hL hyL
    rw [heq] at hyL ⊢
    have hyx := (on_line.mp hyL).1
    have hz (z : Point n) (hz : z ∈ (I ∪ s) ∩ punctured x y) : z = y := by
      by_contra hzy
      obtain ⟨hzu,hzL⟩ := mem_inter.mp hz
      obtain ⟨hzx,hd⟩ := on_line.mp hzL
      rcases mem_union.mp hzu with hzi|hzs
      · exact hI x hx y hy z hzi hyx.symm (Ne.symm hzy) hzx.symm hd
      · have hm : z ∈ joining I := mem_biUnion.mpr ⟨x,hx,mem_biUnion.mpr
          ⟨y,mem_erase.mpr ⟨hyx,hy⟩,adjacent_iff.mpr ⟨hyx,hzx,hzy,hd⟩⟩⟩
        exact disjoint_left.mp hs hm hzs
    exact card_le_one.mpr fun a ha b hb => (hz _ ha).trans (hz _ hb).symm
  · have hd : Disjoint I L := disjoint_left.mpr (fun y hy hyL => he ⟨y,hy,hyL⟩)
    rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp hd,empty_union]
    exact h L hL

def jointMass (I : Finset (Point n)) (p : ℝ) :=
  prob p univ (fun s => I ⊆ iso (triples n) s)

def separateMass (I : Finset (Point n)) (p : ℝ) :=
  p^I.card * ∏ x ∈ I, siteProduct x p

theorem joint_impossible (hI : ¬ RandomGrid.Legal I) (p : ℝ) : jointMass I p = 0 := by
  have he (s : Finset (Point n)) : ¬ I ⊆ iso (triples n) s := by
    intro h
    apply hI
    intro x hx y hy z hz hxy hyz hxz hd
    have h₁ := (mem_sdiff.mp (h hx))
    exact h₁.2 (incident.mpr ⟨h₁.1,y,(mem_sdiff.mp (h hy)).1,z,(mem_sdiff.mp (h hz)).1,
      hxy,hyz,hxz,hd⟩)
  unfold jointMass prob avg
  exact sum_eq_zero (fun s _ => by simp [test,he s])

theorem joint_compare (hI : RandomGrid.Legal I) (hp : 0 < p) (hu : p < 1) :
    (1-p)^(joining I).card * separateMass I p ≤ jointMass I p ∧
    jointMass I p ≤ Real.exp (totalCost p univ I anchors) * separateMass I p := by
  have h := forced_many I (subset_univ I) (subset_univ (joining I)) hp.le hu
    (a := pencil) (fun _ _ => test_pos _) (fun x _ => pencil_anti x)
    (fun x _ => pencil_support x) (by
      intro s hs
      apply prod_le_prod (fun _ _ => test_pos ..)
      intro x hx
      by_cases he : Capped (linesAt x) s
      · simp [pencil,test,he,pencil_clear hI hx hs he]
      · rw [pencil,test,if_neg he]
        exact test_pos ..)
  rw [marked_pencils] at h
  simp_rw [pencil_mean hp] at h
  unfold separateMass
  rw [mul_left_comm,mul_left_comm (Real.exp _)]
  exact h

end
end Conditioning.Square
