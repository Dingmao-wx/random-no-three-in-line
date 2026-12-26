import FixedOptimum

/-! Bound the witness load for the arrival score w by a separate score v.
The comparison is needed only after forcing the witness vertex. -/
namespace Conditioning.Bridges
open Finset Real Decouple Stein Slices
noncomputable section
open scoped Classical
variable {α : Type*} [DecidableEq α] [Fintype α] {m K J B k S : ℕ}
variable {p a b c d t R δ A : ℝ}
variable (H : Finset (Finset α)) (r : Finset α → ℕ)
variable (G : Links α K) (w v : Score α)

def Resets : Prop :=
  ∀ (s : Finset α) (y : α), y ∉ s → ∀ z ∈ s, ∀ x ∈ G.nbr y z,
    w.val x (insert x (insert y s)) ≤ v.val x (insert x s)

omit [Fintype α] in
theorem reset_incoming (h : Resets G w v) (s : Finset α) (y : α) (hy : y ∉ s) :
    (witnessScore G w y).incoming (insert y s) ≤ (witnessScore G v y).incoming s := by
  rw [Score.incoming,sum_insert hy,Score.incoming]
  have hz : (witnessScore G w y).val y (insert y s) = 0 := by simp [witnessScore,G.empty]
  rw [hz,zero_add]
  exact sum_le_sum fun z hzs => div_le_div_of_nonneg_right
    (sum_le_sum (h s y hy z hzs)) (Nat.cast_nonneg _)

theorem vacant_comparison (hp : 0 ≤ p) (hu : p ≤ 1/2) (y : α)
    {f g : Finset α → ℝ} (hf : ∀ s, 0 ≤ f s) (hg : ∀ s, 0 ≤ g s)
    (h : ∀ s, y ∉ s → f (insert y s) ≤ g s) :
    avg p univ (put y f) ≤ 2 * avg p univ g := by
  have hu' : p ≤ 1 := by linarith
  have he : put y (put y f) = put y f := by funext s; simp [put]
  have hx : avg p univ (put y f) - avg p univ (mark {y} (put y f)) ≤ avg p univ g := by
    rw [avg_sub]
    apply avg_mono hp hu'
    intro s _
    by_cases hy : y ∈ s
    · simp [mark,hy,hg s]
    simpa [mark,put,hy] using h s hy
  rw [force_one (mem_univ y),he] at hx
  have hn : 0 ≤ avg p univ (put y f) := by
    rw [← avg_const p 0 (univ : Finset α)]
    exact avg_mono hp hu' (fun s _ => hf _)
  linarith only [hx,mul_le_mul_of_nonneg_right hu hn]

theorem reset_average (h : Resets G w v) (hp : 0 ≤ p) (hu : p ≤ 1/2) :
    avg p univ (loadSum G w) ≤ (Fintype.card α:ℝ)*(p*(2*secondBudget v p)) := by
  let f := fun (y : α) (s : Finset α) => ((witnessScore G w y).incoming s)^2
  have he : loadSum G w = fun s => ∑ y, mark {y} (f y) s := by
    funext s
    simp only [mark,singleton_subset_iff,← sum_filter,loadSum,f]
    simp
  have ha : avg p univ (loadSum G w) = ∑ y, avg p univ (mark {y} (f y)) := by
    rw [he]
    simp only [avg,mul_sum]
    rw [sum_comm]
  rw [ha,← card_univ,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun y hy => ?_
  rw [force_one hy]
  apply mul_le_mul_of_nonneg_left _ hp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (witness_second G v hp (by linarith) y) (by norm_num : (0:ℝ) ≤ 2))
  exact vacant_comparison hp hu y (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    (fun s hs => pow_le_pow_left₀ (sum_nonneg (fun _ _ => (witnessScore G w y).pos ..))
      (reset_incoming G w v h s y hs) 2)

theorem reset_slice (h : Resets G w v) (hm : Central α p m) :
    slice univ m (loadSum G w) ≤ 55296*((Fintype.card α:ℝ)*(p*secondBudget v p)) := by
  refine (three_slice hm (square_three (witnessScore G w))).trans ?_
  exact (mul_le_mul_of_nonneg_left (reset_average G w v h hm.hp hm.hu)
    (by norm_num : (0:ℝ) ≤ 27648)).trans_eq (by ring)

end
end Conditioning.Bridges
