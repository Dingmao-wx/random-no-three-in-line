import IndependentField

/-! Total variation on varying finite configuration spaces via inclusion probabilities. -/
namespace Conditioning.Pattern
open Finset Factorial Filter Topology
noncomputable section
variable {α : Type*} [DecidableEq α] {S : Finset α} {x : α}
  {g : Finset α → ℝ} {B : ℝ}

variable [Fintype α]
variable {w u : Finset α → ℝ} {X Y : Finset α → Finset α}


def atom (w : Finset α → ℝ) (X : Finset α → Finset α) (A : Finset α) :=
  ∑ s ∈ (univ : Finset α).powerset.filter (fun s => X s = A), w s

def distance (w : Finset α → ℝ) (X : Finset α → Finset α)
    (u : Finset α → ℝ) (Y : Finset α → Finset α) :=
  (∑ A ∈ (univ : Finset α).powerset, |atom w X A - atom u Y A|) / 2

theorem atom_formula (w : Finset α → ℝ) (X : Finset α → Finset α) (g : Finset α → ℝ) :
    evaluate w X g = ∑ A ∈ (univ : Finset α).powerset, atom w X A * g A := by
  unfold atom evaluate
  simp_rw [sum_filter,sum_mul,ite_mul,zero_mul]
  rw [sum_comm (s := (univ : Finset α).powerset)]
  apply sum_congr rfl
  intro s _
  rw [sum_ite_eq,if_pos (mem_powerset.mpr (subset_univ _))]

theorem distance_witness (w u : Finset α → ℝ) (X Y : Finset α → Finset α) :
    ∃ g : Finset α → ℝ, (∀ A, |g A| ≤ 1) ∧
      distance w X u Y = (evaluate w X g - evaluate u Y g)/2 := by
  let g := fun A => if atom w X A ≤ atom u Y A then (-1:ℝ) else 1
  refine ⟨g,fun A => by unfold g; split <;> norm_num,?_⟩
  rw [distance,atom_formula,atom_formula,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro A _
  unfold g
  split
  · rename_i h; rw [abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rename_i h; rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]; ring

theorem test_bound (w u : Finset α → ℝ) (X Y : Finset α → Finset α)
    (hg : ∀ A, |g A| ≤ 1) :
    |evaluate w X g - evaluate u Y g| ≤ 2 * distance w X u Y := by
  rw [distance,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),atom_formula,atom_formula,
    ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun A _ => ?_)
  rw [← sub_mul,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hg A)

variable {β : ℕ → Type*} [∀ n, Fintype (β n)] [∀ n, DecidableEq (β n)]
  {J K : ∀ n, Finset (β n) → ℝ} {μ : ℝ}

omit [∀ n, DecidableEq (β n)] in
theorem comparison_limit
    (hl : ∀ k, Tendsto (fun n => layer (J n) k) atTop (𝓝 (μ^k / k.factorial)))
    (hd : ∀ k, Tendsto (fun n => discrepancy (J n) (K n) k) atTop (𝓝 0)) (m : ℕ) :
    Tendsto (fun n => comparison (J n) (K n) m) atTop
      (𝓝 (2*((2*μ)^m / m.factorial))) := by
  have hk : Tendsto (fun n => layer (K n) m - layer (J n) m) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hd m)
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    refine Eventually.of_forall fun n => ?_
    rw [Real.norm_eq_abs,abs_sub_comm,layer,layer,← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  have hs := tendsto_finset_sum (range m) (fun k _ => (hd k).const_mul (2^k))
  have ht := (((hl m).const_mul (2^m)).add ((hk.add (hl m)).const_mul (2^m))).add hs
  simp only [sub_add_cancel,mul_zero,sum_const_zero,add_zero,zero_add] at ht
  convert ht using 2
  ring

variable {W U : ∀ n, Finset (β n) → ℝ} {F G : ∀ n, Finset (β n) → Finset (β n)}

theorem test_limit
    (hw : ∀ᶠ n in atTop, ∀ s, 0 ≤ W n s) (hu : ∀ᶠ n in atTop, ∀ s, 0 ≤ U n s)
    (hl : ∀ k, Tendsto (fun n => layer (inclusion (W n) (F n)) k) atTop (𝓝 (μ^k / k.factorial)))
    (hd : ∀ k, Tendsto (fun n =>
      discrepancy (inclusion (W n) (F n)) (inclusion (U n) (G n)) k) atTop (𝓝 0))
    (g : ∀ n, Finset (β n) → ℝ) (hg : ∀ n A, |g n A| ≤ 1) :
    Tendsto (fun n => evaluate (W n) (F n) (g n) - evaluate (U n) (G n) (g n)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have ht := (NormedSpace.expSeries_div_hasSum_exp ℝ (2*μ)).summable.tendsto_atTop_zero.const_mul 2
  rw [mul_zero] at ht
  obtain ⟨m,hm⟩ := (ht.eventually_lt_const he).exists
  filter_upwards [hw,hu,(comparison_limit hl hd m).eventually_lt_const hm] with n hn h' h
  rw [Real.dist_eq,sub_zero]
  exact (pattern_bound hn h' (F n) (G n) (hg n) m).trans_lt h

theorem distance_limit
    (h : ∀ g : ∀ n, Finset (β n) → ℝ, (∀ n A, |g n A| ≤ 1) →
      Tendsto (fun n => evaluate (W n) (F n) (g n) - evaluate (U n) (G n) (g n)) atTop (𝓝 0)) :
    Tendsto (fun n => distance (W n) (F n) (U n) (G n)) atTop (𝓝 0) := by
  choose g hg he using fun n => distance_witness (W n) (U n) (F n) (G n)
  have ht := (h g hg).div_const 2
  rw [zero_div] at ht
  exact ht.congr' (Eventually.of_forall fun n => (he n).symm)

end
end Conditioning.Pattern
