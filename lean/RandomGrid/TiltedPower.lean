import RandomGrid.MixedPower

/-! Moment expansion with an arbitrary nonnegative density. -/
namespace RandomGrid.Scan.Process
open Finset
noncomputable section
open scoped Classical

variable {ι σ α : Type*} {P : Process ι σ} {l : List ι} {s : σ}
    {S : Finset α} {Z : σ → ℝ} {g : α → σ → ℝ} {a : α → ℝ} {β M : ℝ} {k : ℕ}

theorem tilted_mixed_power (hz : ∀ t, P.Reach l s t → 0 ≤ Z t)
    (ha : ∀ i ∈ S, 0 ≤ a i) (hb : 0 ≤ β) (hm : 0 ≤ M)
    (hg : ∀ t, P.Reach l s t → ∀ i ∈ S, g i t ∈ Set.Icc 0 β)
    (mix : ∀ T ⊆ S, T.card ≤ k →
      P.run l s (fun t => Z t * ∏ i ∈ T, g i t) ≤ M*(∏ i ∈ T, a i))
    (m : ℕ) (T : Finset α) (ht : T ⊆ S) (hk : T.card + m ≤ k) :
    P.run l s (fun t => Z t * (∏ i ∈ T, g i t)*(∑ i ∈ S, g i t)^m) ≤
      M*(∏ i ∈ T, a i)*((∑ i ∈ S, a i)+k*β)^m := by
  induction m generalizing T with
  | zero => simpa using mix T ht (by omega)
  | succ m ih =>
    let D := (∑ i ∈ S, a i)+k*β
    let B := M*(∏ i ∈ T, a i)*D^m
    have hd : 0 ≤ D := add_nonneg (sum_nonneg ha) (by positivity)
    have hB : 0 ≤ B := mul_nonneg (mul_nonneg hm (prod_nonneg (fun i hi => ha i (ht hi))))
      (pow_nonneg hd _)
    have bound (i : α) (hi : i ∈ S) :
        P.run l s (fun t => Z t * (∏ j ∈ T, g j t)*(∑ j ∈ S, g j t)^m*g i t) ≤
          B*(a i + if i ∈ T then β else 0) := by
      by_cases he : i ∈ T
      · rw [if_pos he]
        have hh := ih T ht (by omega)
        have hu := mul_le_mul_of_nonneg_left hh hb
        rw [← run_mul] at hu
        refine le_trans (run_mono ?_) (hu.trans ?_)
        · intro t h
          dsimp only
          rw [mul_comm β]
          apply mul_le_mul_of_nonneg_left (hg t h i hi).2
          exact mul_nonneg (mul_nonneg (hz t h) (prod_nonneg (fun j hj => (hg t h j (ht hj)).1)))
            (pow_nonneg (sum_nonneg (fun j hj => (hg t h j hj).1)) _)
        · change β*B ≤ _
          rw [mul_comm β]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (ha i hi)) hB
      · have hu := ih (insert i T) (insert_subset hi ht) (by rw [card_insert_of_not_mem he]; omega)
        simp_rw [prod_insert he] at hu
        rw [if_neg he,add_zero]
        refine le_trans (le_of_eq (run_congr ?_)) (hu.trans_eq ?_)
        · intro t _
          ring
        · unfold B D
          ring
    have hsum : ∑ i ∈ S, (a i + if i ∈ T then β else 0) ≤ D := by
      rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr ht,
        sum_const,nsmul_eq_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast (show T.card ≤ k by omega)) hb)
    have hu := sum_le_sum bound
    rw [← run_sum,← mul_sum] at hu
    simp only [← mul_sum] at hu
    simp only [pow_succ,← mul_assoc]
    exact hu.trans (mul_le_mul_of_nonneg_left hsum hB)

theorem tilted_power_bound (hz : ∀ t, P.Reach l s t → 0 ≤ Z t)
    (ha : ∀ i ∈ S, 0 ≤ a i) (hb : 0 ≤ β) (hm : 0 ≤ M)
    (hg : ∀ t, P.Reach l s t → ∀ i ∈ S, g i t ∈ Set.Icc 0 β)
    (mix : ∀ T ⊆ S, T.card ≤ k →
      P.run l s (fun t => Z t * ∏ i ∈ T, g i t) ≤ M*(∏ i ∈ T, a i)) :
    P.run l s (fun t => Z t * (∑ i ∈ S, g i t)^k) ≤ M*((∑ i ∈ S, a i)+k*β)^k := by
  simpa using tilted_mixed_power hz ha hb hm hg mix k ∅ (empty_subset S) (by simp)

end
end RandomGrid.Scan.Process
