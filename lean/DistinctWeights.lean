import ConditioningMass
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Weighted sampling with replacement compared with distinct tuples. -/
namespace Conditioning.Factorial
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α] {q : α → ℝ} {B : ℝ}

theorem peel (R : Finset α) (k : ℕ) (f : Finset α → α → ℝ) :
    (∑ I ∈ R.powersetCard (k+1), ∑ x ∈ I, f (I.erase x) x) =
    ∑ J ∈ R.powersetCard k, ∑ x ∈ R \ J, f J x := by
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun a _ => ⟨a.1.erase a.2,a.2⟩) (fun b _ => ⟨insert b.2 b.1,b.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨I,x⟩ h
    simp only [mem_sigma,mem_powersetCard,mem_sdiff] at h ⊢
    exact ⟨⟨(erase_subset ..).trans h.1.1,by rw [card_erase_of_mem h.2,h.1.2]; omega⟩,
      h.1.1 h.2,not_mem_erase _ _⟩
  · rintro ⟨J,x⟩ h
    simp only [mem_sigma,mem_powersetCard,mem_sdiff] at h ⊢
    exact ⟨⟨insert_subset_iff.mpr ⟨h.2.1,h.1.1⟩,by rw [card_insert_of_not_mem h.2.2,h.1.2]⟩,
      mem_insert_self ..⟩
  · rintro ⟨I,x⟩ h
    simp only [mem_sigma] at h
    simp only [insert_erase h.2]
  · rintro ⟨J,x⟩ h
    simp only [mem_sigma,mem_sdiff] at h
    simp only [erase_insert h.2.2]
  · intros; rfl

def weight (q : α → ℝ) (I : Finset α) := ∏ x ∈ I, q x

def distinct (R : Finset α) (q : α → ℝ) (k : ℕ) :=
  (k.factorial:ℝ) * ∑ I ∈ R.powersetCard k, weight q I

omit [DecidableEq α] in
theorem weight_nn (hq : ∀ x, 0 ≤ q x) (I : Finset α) : 0 ≤ weight q I :=
  prod_nonneg (fun _ _ => hq _)

omit [DecidableEq α] in
theorem distinct_nn (hq : ∀ x, 0 ≤ q x) (R : Finset α) (k : ℕ) : 0 ≤ distinct R q k :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => weight_nn hq _)

theorem peel_weight (R : Finset α) (q : α → ℝ) (k : ℕ) (L : Finset α → α → ℝ) :
    (∑ I ∈ R.powersetCard (k+1), weight q I * ∑ x ∈ I, L (I.erase x) x) =
    ∑ J ∈ R.powersetCard k, weight q J * ∑ x ∈ R \ J, q x * L J x := by
  have h := peel R k (fun J x => weight q J * (q x * L J x))
  simp only [← mul_sum] at h
  rw [← h]
  apply sum_congr rfl
  intro I _
  rw [mul_sum]
  apply sum_congr rfl
  intro x hx
  rw [← mul_assoc,weight,weight,prod_erase_mul _ _ hx]

theorem distinct_step (R : Finset α) (q : α → ℝ) (k : ℕ) :
    distinct R q (k+1) =
      (k.factorial:ℝ) * ∑ J ∈ R.powersetCard k, weight q J * ∑ x ∈ R \ J, q x := by
  have h := peel_weight R q k (fun _ _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  rw [distinct,Nat.factorial_succ,Nat.cast_mul,← h,mul_comm _ (k.factorial:ℝ),mul_assoc,mul_sum]
  apply congrArg (fun r : ℝ => (k.factorial:ℝ) * r)
  apply sum_congr rfl
  intro I hI
  rw [(mem_powersetCard.mp hI).2,mul_comm]

theorem distinct_le (R : Finset α) (hq : ∀ x, 0 ≤ q x) (k : ℕ) :
    distinct R q k ≤ (∑ x ∈ R, q x)^k := by
  induction k with
  | zero => simp [distinct,weight]
  | succ k ih =>
    rw [pow_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (sum_nonneg fun _ _ => hq _))
    rw [distinct_step,distinct,mul_assoc,sum_mul]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun J _ =>
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sdiff_subset
        (fun _ _ _ => hq _)) (weight_nn hq J)) (by positivity)

theorem collision_step (R : Finset α) (hq : ∀ x, 0 ≤ q x) (hb : ∀ x, q x ≤ B)
    (hB : 0 ≤ B) (k : ℕ) :
    distinct R q k * (∑ x ∈ R, q x) - distinct R q (k+1) ≤
      (k:ℝ)*B * (∑ x ∈ R, q x)^k := by
  rw [mul_comm ((k:ℝ)*B)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (distinct_le R hq k) (by positivity))
  rw [distinct_step,distinct,mul_assoc,← mul_sub,mul_assoc,sum_mul,sum_mul,← sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro J hj
  obtain ⟨hs,he⟩ := mem_powersetCard.mp hj
  rw [← mul_sub,← sum_sdiff hs,add_sub_cancel_left]
  exact mul_le_mul_of_nonneg_left ((sum_le_card_nsmul J q B (fun _ _ => hb _)).trans_eq
    (by rw [nsmul_eq_mul,he])) (weight_nn hq J)

theorem collision_bound (R : Finset α) (hq : ∀ x, 0 ≤ q x) (hb : ∀ x, q x ≤ B)
    (hB : 0 ≤ B) (k : ℕ) :
    (∑ x ∈ R, q x)^(k+1) - distinct R q (k+1) ≤
      (k:ℝ)^2*B * (∑ x ∈ R, q x)^k := by
  have hm : 0 ≤ ∑ x ∈ R, q x := sum_nonneg fun _ _ => hq _
  induction k with
  | zero => simp [distinct_step,weight]
  | succ k ih =>
    have hh := mul_le_mul_of_nonneg_right ih hm
    have he := collision_step R hq hb hB (k+1)
    have hn := mul_nonneg (show (0:ℝ) ≤ k from Nat.cast_nonneg _) (mul_nonneg hB (pow_nonneg hm (k+1)))
    push_cast at *
    rw [pow_succ _ (k+1)]
    rw [mul_assoc,← pow_succ] at hh
    linarith only [hh,he,hn]

/-- A weighted row bound on the charge for inserting one point gives an
explicit factorial-moment estimate. No independence assumption is used. -/
theorem transfer (R : Finset α) (hq : ∀ x, 0 ≤ q x) (hb : ∀ x, q x ≤ B)
    (hB : 0 ≤ B) (k : ℕ) (J : Finset α → ℝ) (L : Finset α → α → ℝ) {D : ℝ}
    (hD : 0 ≤ D)
    (hd : ∀ I ∈ R.powersetCard (k+1),
      |J I - weight q I| ≤ weight q I * ∑ x ∈ I, L (I.erase x) x)
    (hr : ∀ U ∈ R.powersetCard k, ∑ x ∈ R \ U, q x * L U x ≤ D) :
    |((k+1).factorial:ℝ) * ∑ I ∈ R.powersetCard (k+1), J I - (∑ x ∈ R,q x)^(k+1)| ≤
      (((k:ℝ)+1)*D+(k:ℝ)^2*B) * (∑ x ∈ R,q x)^k := by
  refine (abs_sub_le _ (distinct R q (k+1)) _).trans ?_
  rw [add_mul]
  apply add_le_add
  · rw [distinct,← mul_sub,← sum_sub_distrib,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    have h := (abs_sum_le_sum_abs _ _).trans (sum_le_sum hd)
    rw [peel_weight] at h
    refine (mul_le_mul_of_nonneg_left (h.trans (sum_le_sum fun U hu =>
      mul_le_mul_of_nonneg_left (hr U hu) (weight_nn hq U))) (Nat.cast_nonneg _)).trans ?_
    rw [← sum_mul,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (distinct_le R hq k) (by positivity))
    unfold distinct
    apply le_of_eq; ring
  · rw [abs_of_nonpos (sub_nonpos.mpr (distinct_le R hq _)),neg_sub]
    exact collision_bound R hq hb hB k

end
end Conditioning.Factorial
