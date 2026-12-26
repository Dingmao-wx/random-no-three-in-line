import ScoreObservation

/-! Normalize the load at one potential obstruction by a second decreasing score. -/
namespace Conditioning.Stein
open Finset Real Decouple
noncomputable section
variable {α : Type*} [DecidableEq α] [Fintype α] {p : ℝ} {K : ℕ}

structure Links (α : Type*) (K : ℕ) where
  nbr : α → α → Finset α
  pos : 0 < K
  size : ∀ y z, (nbr y z).card ≤ K
  symm : ∀ y z x, x ∈ nbr y z ↔ z ∈ nbr y x
  empty : ∀ y, nbr y y = ∅

variable (G : Links α K) (w : Score α)

theorem nbr_swap (y : α) (s : Finset α) (f : α → ℝ) :
    (∑ z ∈ s, ∑ x ∈ G.nbr y z, f x) = ∑ x, ∑ _z ∈ s ∩ G.nbr y x, f x := by
  have h (z : α) : (∑ x ∈ G.nbr y z, f x) = ∑ x, if z ∈ G.nbr y x then f x else 0 := by
    rw [← sum_filter,show univ.filter (fun x => z ∈ G.nbr y x) = G.nbr y z by
      ext x; simp [G.symm y z x]]
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_filter,show s.filter (fun z => z ∈ G.nbr y x) = s ∩ G.nbr y x by ext; simp]

def witnessScore (y : α) : Score α where
  val z s := (∑ x ∈ G.nbr y z, w.val x (insert x s)) / K
  pos _ _ := div_nonneg (sum_nonneg fun _ _ => w.pos ..) (Nat.cast_nonneg _)
  cap z s := by
    have hk : (0:ℝ) < K := by exact_mod_cast G.pos
    rw [div_le_iff₀ hk,one_mul]
    refine (sum_le_sum (fun x _ => w.cap x (insert x s))).trans ?_
    simpa using (Nat.cast_le.mpr (G.size y z) :
      ((G.nbr y z).card:ℝ) ≤ K)
  anti z := fun _ _ h => div_le_div_of_nonneg_right
    (sum_le_sum fun x _ => w.anti x (insert_subset_insert x h)) (Nat.cast_nonneg _)

theorem witness_identity (y : α) (s : Finset α) :
    (K:ℝ) * (witnessScore G w y).incoming s =
      ∑ x, ((s ∩ G.nbr y x).card:ℝ) * w.val x (insert x s) := by
  have hk : (0:ℝ) < K := by exact_mod_cast G.pos
  simp only [Score.incoming,witnessScore,div_eq_mul_inv,← sum_mul]
  rw [← div_eq_mul_inv,mul_div_cancel₀ _ hk.ne']
  rw [nbr_swap]
  simp only [sum_const,nsmul_eq_mul]

theorem witness_out (hp : 0 ≤ p) (y : α) (s : Finset α) :
    (witnessScore G w y).out p s ≤ w.out p s := by
  let u := witnessScore G w y
  calc
    _ ≤ p * ∑ z, u.val z s := by
      rw [mul_sum]
      exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (u.anti z (subset_insert ..)) hp
    _ ≤ _ := by
      change p * (∑ z, (∑ x ∈ G.nbr y z, w.val x (insert x s)) / K) ≤ _
      simp only [div_eq_mul_inv,← sum_mul]
      rw [nbr_swap,Score.out]
      simp only [sum_const,nsmul_eq_mul,univ_inter,sum_mul,mul_sum]
      have hk : (0:ℝ) < K := by exact_mod_cast G.pos
      refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ hp
      rw [← div_eq_mul_inv,div_le_iff₀ hk,mul_comm _ (K:ℝ)]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (G.size y x)) (w.pos ..)

end
end Conditioning.Stein
