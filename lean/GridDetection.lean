import HereditaryMoves
import ShortWitness

/-! A lost grid isolate has a partner on the line through the new point.
If the insertion passes the relaxed test, that line must be short. -/
namespace Conditioning.Bridges
open Finset Real Decouple Stein Slices Square RandomGrid
noncomputable section
open scoped Classical
variable {n K m : ℕ} {p : ℝ}

theorem grid_rank (n : ℕ) : RankOf (triples n) M := by
  intro s
  obtain ⟨T,hs,hl,he⟩ := maximum_attained s
  exact ⟨T,(maximum_iff _ _).mpr ⟨hs,hl,he⟩,he⟩

theorem grid_singleton (x : Point n) : Conditioning.Legal (triples n) {x} := by
  apply (legal_iff _).mpr
  intro y hy z hz _ _ h
  exact False.elim (h ((mem_singleton.mp hy).trans (mem_singleton.mp hz).symm))

theorem grid_loss {x y : Point n} {s : Finset (Point n)}
    (hy : y ∈ removed (triples n) s x) :
    (s ∩ adjacent y x).Nonempty := by
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hy
  obtain ⟨hs,hn⟩ := mem_sdiff.mp ha
  have hh : y ∈ core (triples n) (insert x s) := by
    by_contra h
    exact hb (mem_sdiff.mpr ⟨mem_insert_of_mem hs,h⟩)
  obtain ⟨_,z,hz,t,ht,hyz,hzt,hyt,hd⟩ := Square.incident.mp hh
  rcases mem_insert.mp hz with rfl|hz'
  · exact ⟨t,mem_inter.mpr ⟨(mem_insert.mp ht).resolve_left hzt.symm,
      adjacent_iff.mpr ⟨hyz.symm,hyt.symm,hzt.symm,hd⟩⟩⟩
  rcases mem_insert.mp ht with rfl|ht'
  · refine ⟨z,mem_inter.mpr ⟨hz',adjacent_iff.mpr ⟨hyt.symm,hyz.symm,hzt,?_⟩⟩⟩
    unfold det at *
    linear_combination -hd
  exact False.elim (hn (Square.incident.mpr ⟨hs,z,hz',t,ht',hyz,hzt,hyt,hd⟩))

theorem grid_detect (n : ℕ) (hk : 0 < K) :
    Detects (triples n) (shortLinks K n hk) (longScore K n) := by
  intro s x _ hw y hy
  obtain ⟨z,hz⟩ := grid_loss hy
  obtain ⟨hzs,ha⟩ := mem_inter.mp hz
  have hc : Capped (longLines K x) (insert x s) := by
    by_contra hh
    simp [longScore,longTest,test,hh] at hw
  obtain ⟨hxy,hzy,hzx,hd⟩ := adjacent_iff.mp ha
  have hb : lineLoad x y ≤ K := by
    rw [lineLoad,if_neg hxy]
    refine Nat.cast_le.mpr (le_of_not_gt fun h => ?_)
    have hL : punctured x y ∈ longLines K x :=
      mem_filter.mpr ⟨mem_image_of_mem _ (mem_erase.mpr ⟨hxy.symm,mem_univ _⟩),h⟩
    have det' : det x y z = 0 := by unfold det at *; linear_combination -hd
    have hys := (mem_sdiff.mp (mem_sdiff.mp hy).1).1
    exact hzy (card_le_one.mp (hc _ hL) z
      (mem_inter.mpr ⟨mem_insert_of_mem hzs,on_line.mpr ⟨hzx,det'⟩⟩) y
      (mem_inter.mpr ⟨mem_insert_of_mem hys,through hxy.symm⟩))
  exact ⟨z,mem_inter.mpr ⟨hzs,(near_iff K).mpr ⟨by rwa [lineLoad_symm],ha⟩⟩⟩

def gridLinks (n : ℕ) : Links (Point n) (Fintype.card (Point n)+1) where
  nbr := adjacent
  pos := Nat.succ_pos _
  size y z := (card_le_univ _).trans (Nat.le_succ _)
  symm y z x := by
    rw [adjacent_iff,adjacent_iff]
    constructor <;> rintro ⟨h₁,h₂,h₃,hd⟩ <;> refine ⟨h₂,h₁,h₃.symm,?_⟩ <;>
      unfold det at * <;> linear_combination -hd
  empty y := by simp [adjacent]

theorem grid_all (n : ℕ) : Detects (triples n) (gridLinks n) (white (Point n)) :=
  fun _ _ _ _ _ hy => grid_loss hy

theorem grid_row (y : Point n) : row (gridLinks n) y ≤ rowBound n :=
  (sum_le_sum fun z _ => adjacent_bound y z).trans (load_row y)

theorem grid_extends (K n : ℕ) : ExtendsFree (triples n) (longScore K n) := by
  intro s x _ hf
  have hh : Capped (longLines K x) (insert x s) :=
    fun L hL => (iso_iff.mp hf).2 L (mem_filter.mp hL).1
  simp [longScore,longTest,test,hh]

end
end Conditioning.Bridges
