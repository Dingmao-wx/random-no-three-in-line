import DistinctWeights
import BernCoupling
import Persistence

/-! A deletion inequality and its consequences on the uniform slices. -/
namespace Conditioning.Slices
open Finset Decouple
noncomputable section
variable {α : Type*} [DecidableEq α] {v : Finset α} {f : Finset α → ℝ}
  {j m : ℕ} {p : ℝ}


def slice (v : Finset α) (j : ℕ) (f : Finset α → ℝ) :=
  (∑ s ∈ v.powersetCard j, f s) / (v.card.choose j:ℝ)

structure Deletion (f : Finset α → ℝ) : Prop where
  nn : ∀ s, 0 ≤ f s
  bound : ∀ s, f s ≤ s.card
  drop : ∀ s, ((s.card:ℝ)-1) * f s ≤ ∑ x ∈ s, f (s.erase x)

def count (H : Finset (Finset α)) (R s : Finset α) := (R ∩ iso H s).card

def capped (H : Finset (Finset α)) (R : Finset α) (k : ℕ) (s : Finset α) : ℝ :=
  ↑(min (count H R s) k)

theorem count_bound (H : Finset (Finset α)) (R s : Finset α) :
    count H R s ≤ s.card :=
  card_le_card (inter_subset_right.trans sdiff_subset)

theorem cap_deletion (H : Finset (Finset α)) (R : Finset α) (k : ℕ) :
    Deletion (capped H R k) := by
  refine ⟨fun _ => by unfold capped; positivity,fun s => ?_, fun s => ?_⟩
  · unfold capped
    exact_mod_cast (min_le_left _ k).trans (count_bound H R s)
  obtain ⟨T,ht,he⟩ := exists_subset_card_eq
    (show min (count H R s) k ≤ (R ∩ iso H s).card from min_le_left _ _)
  have hsub : T ⊆ s := ht.trans (inter_subset_right.trans sdiff_subset)
  have h (x : α) : (T.erase x).card ≤ min (count H R (s.erase x)) k := by
    refine le_min (card_le_card ?_) ((card_le_card (erase_subset ..)).trans
      (he.le.trans (min_le_right ..)))
    intro y hy
    obtain ⟨hne,hy'⟩ := mem_erase.mp hy
    obtain ⟨hr,hi⟩ := mem_inter.mp (ht hy')
    obtain ⟨hs,ho⟩ := mem_sdiff.mp hi
    exact mem_inter.mpr ⟨hr,mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne,hs⟩,
      fun hh => ho (core_mono H (erase_subset ..) hh)⟩⟩
  have hx (x : α) : (T.card:ℝ) - (if x ∈ T then 1 else 0) ≤ capped H R k (s.erase x) := by
    have ha : ((T.erase x).card:ℝ) ≤ capped H R k (s.erase x) := by
      unfold capped
      exact_mod_cast h x
    split
    · rename_i hh
      have hz : ((T.erase x).card:ℝ)+1 = T.card := by exact_mod_cast card_erase_add_one hh
      linarith
    · rename_i hh
      simpa [erase_eq_of_not_mem hh] using ha
  refine le_trans ?_ (sum_le_sum (fun x _ => hx x))
  rw [sum_sub_distrib,← sum_filter,show s.filter (fun x => x ∈ T) = T by
    ext; simp only [mem_filter]; exact ⟨And.right,fun hx => ⟨hsub hx,hx⟩⟩,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,he,capped]
  push_cast
  apply le_of_eq; ring

omit [DecidableEq α] in
theorem slice_const (v : Finset α) (hj : j ≤ v.card) (b : ℝ) :
    slice v j (fun _ => b) = b := by
  have h : (v.card.choose j:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
  rw [slice,sum_const,nsmul_eq_mul,card_powersetCard,mul_div_cancel_left₀ _ h]

theorem Deletion.bounds (hf : Deletion f) (hj : j ≤ v.card) :
    0 ≤ slice v j f ∧ slice v j f ≤ j := by
  refine ⟨div_nonneg (sum_nonneg fun _ _ => hf.nn _) (by positivity),?_⟩
  refine le_trans ?_ (slice_const v hj (j:ℝ)).le
  exact div_le_div_of_nonneg_right (sum_le_sum fun s hs =>
    (hf.bound s).trans_eq (by rw [(mem_powersetCard.mp hs).2])) (Nat.cast_nonneg _)

theorem Deletion.step (hf : Deletion f) (hj : j < v.card) :
    (j:ℝ) * slice v (j+1) f ≤ ((j:ℝ)+1) * slice v j f := by
  have h : (j:ℝ) * (∑ s ∈ v.powersetCard (j+1), f s) ≤
      ((v.card-j:ℕ):ℝ) * ∑ s ∈ v.powersetCard j, f s := by
    rw [mul_sum,mul_sum]
    refine le_trans ?_ ((Factorial.peel v j (fun U _ => f U)).trans ?_).le
    · apply sum_le_sum
      intro s hs
      simpa only [(mem_powersetCard.mp hs).2,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
        using hf.drop s
    · apply sum_congr rfl
      intro s hs
      obtain ⟨ha,hb⟩ := mem_powersetCard.mp hs
      rw [sum_const,nsmul_eq_mul,card_sdiff ha,hb]
  have h₁ : (0:ℝ) < v.card.choose (j+1) := by exact_mod_cast Nat.choose_pos hj
  have h₂ : (0:ℝ) < v.card.choose j := by exact_mod_cast Nat.choose_pos hj.le
  have he : (v.card.choose (j+1):ℝ)*((j:ℝ)+1) =
      (v.card.choose j:ℝ)*(↑(v.card-j:ℕ):ℝ) := by exact_mod_cast Nat.choose_succ_right_eq _ _
  rw [slice,slice,← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ h₁ h₂]
  rw [mul_comm _ (v.card.choose (j+1):ℝ),← mul_assoc,he,
    mul_assoc (v.card.choose j:ℝ),mul_comm _ (v.card.choose j:ℝ)]
  exact mul_le_mul_of_nonneg_left h h₂.le

theorem Deletion.compare (hf : Deletion f) (h : j ≤ m) (hm : m ≤ v.card) :
    (j:ℝ) * slice v m f ≤ (m:ℝ) * slice v j f := by
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ i hi ih =>
    by_cases hz : i = 0
    · have hj : j = 0 := by omega
      rw [hj,Nat.cast_zero,zero_mul]
      exact mul_nonneg (by positivity) (hf.bounds (Nat.zero_le _)).1
    have h₁ := mul_le_mul_of_nonneg_left (hf.step hm) (Nat.cast_nonneg (α := ℝ) j)
    have h₂ := mul_le_mul_of_nonneg_left (ih (by omega)) (show 0 ≤ (i:ℝ)+1 by positivity)
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < i by positivity)
    push_cast
    linarith only [h₁,h₂]

end
end Conditioning.Slices
