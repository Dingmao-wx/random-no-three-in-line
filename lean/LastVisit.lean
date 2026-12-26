import BirthRate
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals

/-! Control last visits by births, including non-monotone paths. -/
namespace Conditioning.Arrival
open Finset Slices
noncomputable section
open scoped Classical
variable {α : Type*} [Fintype α] [DecidableEq α] {i j m : ℕ}

variable (H : Finset (Finset α))

def lastVisit (σ : Ranking α) :=
  ((range (Fintype.card α+1)).filter (fun k => (iso H (firstSet σ k)).Nonempty)).sup id

def before (j : ℕ) :=
  expect (fun σ : Ranking α => if lastVisit H σ < j then (1:ℝ) else 0)

def future (j : ℕ) :=
  ∑ i ∈ Ico j (Fintype.card α), rate H (i+1)

theorem void_prefix (hj : j ≤ Fintype.card α) :
    expect (fun σ : Ranking α => if (iso H (firstSet σ j)).card = 0 then (1:ℝ) else 0) =
      levelProb H univ j 0 := by
  rw [prefix_average hj (fun s => if (iso H s).card = 0 then (1:ℝ) else 0)]
  rw [slice,← sum_filter,sum_const,nsmul_eq_mul,mul_one,levelProb]

theorem before_le (hj : j ≤ Fintype.card α) : before H j ≤ levelProb H univ j 0 := by
  rw [← void_prefix H hj]
  apply expect_mono
  intro σ
  split
  · rename_i ha
    have he : (iso H (firstSet σ j)).card = 0 := by
      by_contra hh
      exact (not_le.mpr ha) (le_sup (f := id) (mem_filter.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le hj),card_pos.mp (Nat.pos_of_ne_zero hh)⟩))
    simp [he]
  · split <;> norm_num

theorem rebirth (σ : Ranking α) (hj : 0 < j) (he : (iso H (firstSet σ j)).card = 0)
    (hl : j ≤ lastVisit H σ) :
    ∃ i ∈ Ico j (Fintype.card α), 1 ≤ birth H σ i := by
  by_contra! bad
  have ha : lastVisit H σ ≤ j-1 := by
    apply Finset.sup_le
    intro k hk
    obtain ⟨_,x,hx⟩ := mem_filter.mp hk
    obtain ⟨hs,hc⟩ := mem_sdiff.mp hx
    change k ≤ j-1
    by_contra! hh
    have hk' : j ≤ k := by omega
    have hi : j ≤ (σ x).val := by
      by_contra! h
      have hy : x ∈ iso H (firstSet σ j) := mem_sdiff.mpr
        ⟨prefix_mem.mpr h,fun hm => hc (core_mono H (prefix_mono σ hk') hm)⟩
      simp [card_eq_zero.mp he] at hy
    have ht : x ∈ iso H (firstSet σ ((σ x).val+1)) :=
      mem_sdiff.mpr ⟨prefix_mem.mpr (Nat.lt_succ_self _),fun hm =>
        hc (core_mono H (prefix_mono σ (Nat.succ_le_of_lt (prefix_mem.mp hs))) hm)⟩
    apply (not_le.mpr (bad _ (mem_Ico.mpr ⟨hi,(σ x).isLt⟩)))
    unfold birth score
    refine le_trans ?_ (single_le_sum (fun _ _ => by split <;> norm_num) ht)
    simp
  omega

theorem visit_gap (hj : 0 < j) (hN : j ≤ Fintype.card α) :
    levelProb H univ j 0 - before H j ≤ future H j := by
  have h : expect (fun σ : Ranking α => if (iso H (firstSet σ j)).card = 0 then (1:ℝ) else 0)
      ≤ expect (fun σ : Ranking α => (if lastVisit H σ < j then (1:ℝ) else 0) +
        ∑ i ∈ Ico j (Fintype.card α), birth H σ i) := by
    apply expect_mono
    intro σ
    have hn := sum_nonneg (s := Ico j (Fintype.card α)) (fun i _ => birth_nn H σ i)
    split
    · rename_i he
      split
      · exact le_add_of_nonneg_right hn
      · rename_i hl
        obtain ⟨i,hi,hb⟩ := rebirth H σ hj he (le_of_not_gt hl)
        rw [zero_add]
        exact hb.trans (single_le_sum (fun i _ => birth_nn H σ i) hi)
    · exact add_nonneg (by split <;> norm_num) hn
  rw [void_prefix H hN,expect_add,expect_sum _ (birth H)] at h
  rw [sub_le_iff_le_add',before,future]
  refine h.trans_eq (congrArg (_ + ·) (sum_congr rfl ?_))
  exact fun i hi => birth_rate H (mem_Ico.mp hi).2

theorem future_nn (j : ℕ) : 0 ≤ future H j :=
  sum_nonneg fun _ _ => rate_nn H _

theorem block_bound (hj : 0 < j) (hm : m ≤ Fintype.card α) :
    (∑ i ∈ Ico j m, rate H (i+1)) ≤ ((m-j:ℕ):ℝ) * rate H j := by
  refine (sum_le_card_nsmul _ _ _ (fun i hi => rate_anti H hj
    (Nat.le_succ_of_le (mem_Ico.mp hi).1) ((Nat.succ_le_of_lt (mem_Ico.mp hi).2).trans hm))).trans_eq ?_
  rw [nsmul_eq_mul,Nat.card_Ico]

theorem future_bound {k : ℕ} (hj : 0 < j) (hm : j ≤ m) (hk : m ≤ k)
    (hN : k ≤ Fintype.card α) :
    future H j ≤ ((m-j:ℕ):ℝ) * rate H j + k * rate H m + Fintype.card α * rate H k := by
  rw [future,← sum_Ico_consecutive _ (hm.trans hk) hN,
    ← sum_Ico_consecutive _ hm hk]
  have aux {a b : ℕ} (ha : 0 < a) (hb : b ≤ Fintype.card α) :
      (∑ i ∈ Ico a b, rate H (i+1)) ≤ b * rate H a :=
    (block_bound H ha hb).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.sub_le b a) (rate_nn H a))
  exact add_le_add (add_le_add (block_bound H hj (hk.trans hN)) (aux (hj.trans_le hm) hN))
    (aux (hj.trans_le (hm.trans hk)) le_rfl)

end
end Conditioning.Arrival
