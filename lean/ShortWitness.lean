import RankCertificate
import LongLines

/-! A blocked positive-score arrival has a witness on a released line. -/
namespace Conditioning.Square
open Finset Real Filter Topology RandomGrid RandomGrid.Scan Decouple Stein
noncomputable section
open scoped Classical
variable {n : ℕ} {p c C d μ : ℝ} {x y : Point n} (K : ℕ)

def nearPair (y z : Point n) :=
  if lineLoad y z ≤ K then adjacent y z else ∅

theorem near_iff {x y z : Point n} :
    x ∈ nearPair K y z ↔ lineLoad y z ≤ K ∧ x ∈ adjacent y z := by
  unfold nearPair
  split <;> simp_all

theorem near_reverse {x y z : Point n} (h : x ∈ nearPair K y z) :
    z ∈ nearPair K y x := by
  obtain ⟨hl,ha⟩ := (near_iff K).mp h
  obtain ⟨hzy,hxy,hxz,hd⟩ := adjacent_iff.mp ha
  have he : punctured y z = punctured y x :=
    line_unique (mem_image_of_mem _ (mem_erase.mpr ⟨hzy,mem_univ _⟩)) (on_line.mpr ⟨hxy,hd⟩)
  rw [lineLoad,if_neg hzy.symm,he] at hl
  refine (near_iff K).mpr ⟨by rwa [lineLoad,if_neg hxy.symm],
    adjacent_iff.mpr ⟨hxy,hzy,hxz.symm,?_⟩⟩
  unfold det at *
  linear_combination -hd

def shortLinks (n : ℕ) (hk : 0 < K) : Links (Point n) K where
  nbr := nearPair K
  pos := hk
  size y z := by
    unfold nearPair
    split
    · rename_i h
      exact_mod_cast (adjacent_bound y z).trans h
    · simp
  symm _ _ _ := ⟨near_reverse K,near_reverse K⟩
  empty y := by simp [nearPair,adjacent]

theorem rank_step (s : Finset (Point n)) (x : Point n) :
    M (insert x s) = M s ∨ M (insert x s) = M s + 1 := by
  obtain ⟨T,hT,hl,he⟩ := maximum_attained s
  have hb := le_maximum (hT.trans (subset_insert x s)) hl
  have hu := maximum_loss (insert x s) s
  have hc : (insert x s \ s).card ≤ 1 :=
    card_le_one.mpr fun a ha b hb => ((mem_insert.mp (mem_sdiff.mp ha).1).resolve_right
      (mem_sdiff.mp ha).2).trans
      ((mem_insert.mp (mem_sdiff.mp hb).1).resolve_right (mem_sdiff.mp hb).2).symm
  omega

theorem short_certificate (n : ℕ) (hk : 0 < K) :
    Certified (shortLinks K n hk) (longScore K n) M := by
  refine ⟨rank_step,fun s => ?_⟩
  obtain ⟨T,hT,hl,he⟩ := maximum_attained s
  refine ⟨T,hT,he,fun x hx hg hm => ?_⟩
  have hc : Capped (longLines K x) (insert x s) := by
    by_contra hh
    simp [longScore,longTest,test,hh] at hg
  have hi : x ∈ core (triples n) (insert x T) := by
    by_contra h
    have ha : Conditioning.Legal (triples n) (insert x T) := by
      intro e hE hs
      exact (legal_iff T).mpr hl e hE fun y hy =>
        (mem_insert.mp (hs hy)).resolve_left fun hyx =>
          h (edge_sub _ hE hs (hyx ▸ hy))
    have hb := le_maximum (insert_subset_insert x hT) ((legal_iff _).mp ha)
    rw [card_insert_of_not_mem (fun ht => hx (hT ht)),hm,he] at hb
    omega
  obtain ⟨_,y,hy,z,hz,hxy,hyz,hxz,hd⟩ := incident.mp hi
  have hy' := (mem_insert.mp hy).resolve_left hxy.symm
  have hz' := (mem_insert.mp hz).resolve_left hxz.symm
  have hb : lineLoad x y ≤ K := by
    rw [lineLoad,if_neg hxy]
    refine Nat.cast_le.mpr (le_of_not_gt fun h => ?_)
    have hL : punctured x y ∈ longLines K x :=
      mem_filter.mpr ⟨mem_image_of_mem _ (mem_erase.mpr ⟨hxy.symm,mem_univ _⟩),h⟩
    exact hyz (card_le_one.mp (hc _ hL) y
      (mem_inter.mpr ⟨mem_insert_of_mem (hT hy'),through hxy.symm⟩) z
      (mem_inter.mpr ⟨mem_insert_of_mem (hT hz'),on_line.mpr ⟨hxz.symm,hd⟩⟩))
  refine ⟨y,hy',z,mem_inter.mpr ⟨hT hz',(near_iff K).mpr ⟨by rwa [lineLoad_symm],
    adjacent_iff.mpr ⟨hxy,hyz.symm,hxz.symm,?_⟩⟩⟩⟩
  unfold det at *
  linear_combination -hd

end
end Conditioning.Square
