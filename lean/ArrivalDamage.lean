import SliceWitness
import SlicePoisson
import RankCertificate

/-! Charge every lost isolate to another selected site, for any finite hypergraph. -/
namespace Conditioning.Bridges
open Finset Real Decouple Stein Slices
noncomputable section
variable {α : Type*} [DecidableEq α] [Fintype α] {p : ℝ}
variable {m K : ℕ} (H : Finset (Finset α))

def white (α : Type*) : Score α where
  val _ _ := 1
  pos _ _ := zero_le_one
  cap _ _ := le_rfl
  anti _ _ _ _ := le_rfl

def freeWeight (R : Finset α) : Score α where
  val y s := if y ∈ R ∧ y ∈ iso H (insert y s) then 1 else 0
  pos _ _ := by split <;> norm_num
  cap _ _ := by split <;> norm_num
  anti y := by
    intro s t h
    dsimp only
    split
    · rename_i ht
      rw [if_pos ⟨ht.1,mem_sdiff.mpr ⟨mem_insert_self ..,
        fun hh => (mem_sdiff.mp ht.2).2 (core_mono H (insert_subset_insert y h) hh)⟩⟩]
    split <;> norm_num

omit [Fintype α] in
theorem free_in (R s : Finset α) :
    (freeWeight H R).incoming s = number H R s := by
  have he : s.filter (fun y => y ∈ R ∧ y ∈ iso H (insert y s)) = R ∩ iso H s := by
    ext y
    by_cases hy : y ∈ s
    · simp [hy,insert_eq_of_mem hy]
    have hn : y ∉ iso H s := fun h => hy (mem_sdiff.mp h).1
    simp [hy,hn]
  simp only [freeWeight,Score.incoming,← sum_filter,he,sum_const,nsmul_eq_mul,mul_one,number]

theorem all_in (s : Finset α) :
    (freeWeight H univ).incoming s = (iso H s).card := by
  rw [free_in,number,univ_inter]

def removed (s : Finset α) (x : α) := iso H s \ iso H (insert x s)
variable (G : Links α K) (w : Score α)

def Detects : Prop := ∀ s x, x ∉ s → 0 < w.val x (insert x s) →
  ∀ y ∈ removed H s x, (s ∩ G.nbr y x).Nonempty

def damage (s : Finset α) :=
  ∑ x ∈ univ \ s, w.val x (insert x s) * (removed H s x).card

theorem damage_cover (hd : Detects H G w) (s : Finset α) :
    damage H w s ≤ K * ∑ y ∈ iso H s, (witnessScore G w y).incoming s := by
  rw [mul_sum]
  simp_rw [witness_identity]
  rw [sum_comm]
  let a := fun x y => ((s ∩ G.nbr y x).card:ℝ) * w.val x (insert x s)
  have hn (x y) : 0 ≤ a x y := mul_nonneg (Nat.cast_nonneg _) (w.pos ..)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show univ \ s ⊆ univ from sdiff_subset) (fun x _ _ => sum_nonneg fun y _ => hn x y))
  refine sum_le_sum fun x hx => ?_
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show removed H s x ⊆ iso H s from sdiff_subset) (fun y _ _ => hn x y))
  apply sum_le_sum
  intro y hy
  rcases (w.pos x (insert x s)).eq_or_lt with h|h
  · exact h.symm.le.trans (hn x y)
  have hc : (1:ℝ) ≤ (s ∩ G.nbr y x).card := by
    exact_mod_cast card_pos.mpr (hd s x (mem_sdiff.mp hx).2 h y hy)
  exact le_mul_of_one_le_left h.le hc

end
end Conditioning.Bridges
