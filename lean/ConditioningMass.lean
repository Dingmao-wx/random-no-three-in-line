import Conditioning
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Conditioning
open Finset
variable {α : Type*}

/-- Exact Bernoulli mass, including levels too large for the ambient set. -/
theorem bernoulli_level [DecidableEq α] (H : Finset (Finset α)) {v d : Finset α}
    (hd : core H d = d) (hv : d ⊆ v) (k : ℕ) {p : ℝ} (hp : p < 1) :
    (∑ s ∈ fibre H v d, if (iso H s).card = k then
      p ^ s.card * (1-p) ^ (v.card-s.card) else 0) =
    (((choices H v d).filter fun x => x.card = k).card : ℝ) *
      (p ^ d.card * (1-p) ^ (v.card-d.card)) * (p / (1-p)) ^ k := by
  classical
  rw [level_mass H hd hv k (fun j => p ^ j * (1-p) ^ (v.card-j)), nsmul_eq_mul]
  by_cases h : d.card + k ≤ v.card
  · have he : v.card-d.card = v.card-(d.card+k)+k := by omega
    have hn : 1-p ≠ 0 := ne_of_gt (sub_pos.mpr hp)
    rw [he, pow_add, pow_add, div_pow]
    field_simp
    ring
  · have hem : ((choices H v d).filter fun x => x.card = k) = ∅ := by
      ext x
      simp only [Finset.not_mem_empty, iff_false]
      intro hx
      obtain ⟨hx, hk⟩ := mem_filter.mp hx
      obtain ⟨hx, hc⟩ := mem_filter.mp hx
      have hi := card_le_card (union_subset hv (mem_powerset.mp hx))
      rw [card_union_of_disjoint hc.1, hk] at hi
      exact h hi
    simp [hem]

variable (t : Finset α) (P R : α → ℝ)

/-- R may be an unnormalized multiple of the zero-isolate measure.
The exceptional budget is absolute, so its scale remains explicit. -/
theorem split_error (good : α → Prop) [DecidablePred good] {δ b : ℝ}
    (hδ : 0 ≤ δ) (hp : ∀ i ∈ t, 0 ≤ P i) (hr : ∀ i ∈ t, 0 ≤ R i)
    (hg : ∀ i ∈ t, good i → |P i - R i| ≤ δ * R i)
    (hb : (∑ i ∈ t.filter (fun i => ¬ good i), (P i + R i)) ≤ b) :
    (∑ i ∈ t, |P i - R i|) ≤ δ * (∑ i ∈ t, R i) + b := by
  apply le_trans _ (add_le_add_left hb (δ * ∑ i ∈ t, R i))
  rw [mul_sum, sum_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  by_cases h : good i
  · simpa [h] using hg i hi h
  · rw [if_pos h]
    have hn := mul_nonneg hδ (hr i hi)
    exact abs_le.mpr ⟨by linarith [hp i hi], by linarith [hr i hi]⟩

theorem total_error :
    |(∑ i ∈ t, R i) - ∑ i ∈ t, P i| ≤ ∑ i ∈ t, |P i - R i| := by
  rw [abs_sub_comm, ← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

/-- The reference mass can be arbitrarily small. No lower bound on the
observed mass beyond positivity is needed. -/
theorem normalized_error (hp : ∀ i ∈ t, 0 ≤ P i)
    (hs : 0 < ∑ i ∈ t, P i) (hr : 0 < ∑ i ∈ t, R i) :
    (∑ i ∈ t, |P i / (∑ j ∈ t, P j) - R i / (∑ j ∈ t, R j)|) ≤
    2 * (∑ i ∈ t, |P i - R i|) / (∑ i ∈ t, R i) := by
  let s := ∑ i ∈ t, P i
  let r := ∑ i ∈ t, R i
  have sn : s ≠ 0 := hs.ne'
  have rn : r ≠ 0 := hr.ne'
  apply (le_div_iff₀ hr).mpr
  rw [sum_mul]
  calc
    _ ≤ ∑ i ∈ t, (|P i - R i| + |r-s| * (P i / s)) := by
      apply sum_le_sum
      intro i hi
      change |P i / s - R i / r| * r ≤ _
      have h : (P i / s - R i / r) * r = P i - R i + (r-s) * (P i / s) := by
        field_simp
        ring
      have hpos : 0 ≤ r := hr.le
      rw [← abs_of_nonneg hpos, ← abs_mul, abs_of_nonneg hpos, h]
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_of_nonneg (div_nonneg (hp i hi) hs.le)]
    _ ≤ _ := by
      simp only [div_eq_mul_inv]
      rw [sum_add_distrib, ← mul_sum, ← sum_mul, show (∑ i ∈ t, P i) = s from rfl,
        mul_inv_cancel₀ sn, mul_one, two_mul]
      exact add_le_add le_rfl (total_error t P R)

/-- Relative good-set error plus exceptional mass at the reference scale
implies positive observed mass and a bound on the conditional laws. -/
theorem rare_comparison (good : α → Prop) [DecidablePred good] {δ ε : ℝ}
    (hδ : 0 ≤ δ) (hsmall : δ + ε < 1)
    (hp : ∀ i ∈ t, 0 ≤ P i) (hr : ∀ i ∈ t, 0 ≤ R i) (hR : 0 < ∑ i ∈ t, R i)
    (hg : ∀ i ∈ t, good i → |P i - R i| ≤ δ * R i)
    (hb : (∑ i ∈ t.filter (fun i => ¬ good i), (P i + R i)) ≤ ε * ∑ i ∈ t, R i) :
    0 < (∑ i ∈ t, P i) ∧
    (∑ i ∈ t, |P i / (∑ j ∈ t, P j) - R i / (∑ j ∈ t, R j)|) ≤ 2 * (δ + ε) := by
  have h := split_error t P R good hδ hp hr hg hb
  rw [← add_mul] at h
  have hs : 0 < ∑ i ∈ t, P i := by
    have hu := (le_abs_self _).trans ((total_error t P R).trans h)
    linarith [mul_lt_mul_of_pos_right hsmall hR]
  refine ⟨hs, (normalized_error t P R hp hs hR).trans ?_⟩
  rw [div_le_iff₀ hR, mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

end Conditioning
