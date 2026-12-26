import NestedIsolates

/-! A path budget for all bounded tests of the complete isolate set. -/
namespace Conditioning.Arrival
open Finset Slices
noncomputable section
open scoped Classical
variable {α : Type*} [Fintype α] [DecidableEq α] {i j m : ℕ}

variable (H : Finset (Finset α)) {a b : ℕ} {g : Finset α → ℝ}

def traceSet (σ : Ranking α) (i : ℕ) := iso H (firstSet σ i)

def cost (σ : Ranking α) (i : ℕ) :=
  ((traceSet H σ i).card:ℝ) - (traceSet H σ (i+1)).card + 2*birth H σ i

theorem born_exact (σ : Ranking α) (i : ℕ) :
    birth H σ i = ((traceSet H σ (i+1) \ traceSet H σ i).card:ℝ) := by
  have he : (traceSet H σ (i+1)).filter (fun x => (σ x).val = i) =
      traceSet H σ (i+1) \ traceSet H σ i := by
    ext x
    rw [mem_filter,mem_sdiff]
    constructor
    · rintro ⟨hx,hx'⟩
      exact ⟨hx,fun hy => (prefix_mem.mp (mem_sdiff.mp hy).1).ne hx'⟩
    · rintro ⟨hx,hn⟩
      have hl := (birth_witness H σ (Nat.le_succ i) hx hn).1
      have hu := prefix_mem.mp (mem_sdiff.mp hx).1
      exact ⟨hx,by omega⟩
  change (∑ x ∈ traceSet H σ (i+1), if (σ x).val = i then (1:ℝ) else 0) = _
  rw [← sum_filter,he,sum_const,nsmul_eq_mul,mul_one]

theorem cost_exact (σ : Ranking α) (i : ℕ) :
    cost H σ i = ((traceSet H σ i \ traceSet H σ (i+1)).card:ℝ) +
      (traceSet H σ (i+1) \ traceSet H σ i).card := by
  rw [cost,born_exact]
  have h (A B : Finset α) : ((A \ B).card:ℝ) + (A ∩ B).card = A.card := by
    exact_mod_cast card_sdiff_add_card_inter A B
  have h₁ := h (traceSet H σ i) (traceSet H σ (i+1))
  have h₂ := h (traceSet H σ (i+1)) (traceSet H σ i)
  rw [inter_comm] at h₂
  linarith

theorem cost_nn (σ : Ranking α) (i : ℕ) : 0 ≤ cost H σ i := by
  rw [cost_exact]; positivity

theorem test_step (hg : ∀ A, |g A| ≤ 1) (σ : Ranking α) (i : ℕ) :
    |g (traceSet H σ i) - g (traceSet H σ (i+1))| ≤ 2 * cost H σ i := by
  by_cases h : traceSet H σ i = traceSet H σ (i+1)
  · rw [h,sub_self,abs_zero]
    exact mul_nonneg (by norm_num) (cost_nn ..)
  have he : 1 ≤ cost H σ i := by
    rw [cost_exact]
    by_contra! hh
    have ht : (traceSet H σ i \ traceSet H σ (i+1)).card +
        (traceSet H σ (i+1) \ traceSet H σ i).card < 1 := by exact_mod_cast hh
    apply h
    exact Subset.antisymm (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega)))
      (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega)))
  exact (abs_sub _ _).trans (by linarith [hg (traceSet H σ i),hg (traceSet H σ (i+1))])

theorem trace_interval (hg : ∀ A, |g A| ≤ 1) (σ : Ranking α) (hai : a ≤ i)
    (hij : i ≤ j) (hjb : j ≤ b) :
    |g (traceSet H σ i) - g (traceSet H σ j)| ≤ 2 * ∑ k ∈ Ico a b, cost H σ k := by
  let f := fun k => g (traceSet H σ k)
  rw [abs_sub_comm]
  change |f j - f i| ≤ _
  rw [← sum_Ico_sub f hij]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := 2 * ∑ k ∈ Ico i j, cost H σ k) ?_ ?_
  · rw [mul_sum]
    apply sum_le_sum
    intro k _
    rw [abs_sub_comm]
    exact test_step H hg σ k
  · exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (Ico_subset_Ico hai hjb) (fun _ _ _ => cost_nn ..)) (by norm_num)

def amount (i : ℕ) := slice univ i (fun s => ((iso H s).card:ℝ))
def budget (a b : ℕ) := amount H a - amount H b + 2 * ((b-a:ℕ):ℝ)*rate H a

theorem cost_budget (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ Fintype.card α) :
    expect (fun σ => ∑ k ∈ Ico a b, cost H σ k) ≤ budget H a b := by
  rw [expect_sum _ (cost H)]
  have he (i : ℕ) (hi : i ∈ Ico a b) :
      expect (fun σ => cost H σ i) = -(amount H (i+1) - amount H i) + 2*rate H (i+1) := by
    have hN := (mem_Ico.mp hi).2.trans_le hb
    rw [← birth_rate H hN,amount,amount,
      ← prefix_average (Nat.succ_le_of_lt hN),← prefix_average hN.le]
    unfold cost traceSet expect
    rw [sum_add_distrib,sum_sub_distrib,← mul_sum]
    ring
  rw [sum_congr rfl he,sum_add_distrib,sum_neg_distrib,sum_Ico_sub _ hab,← mul_sum,budget]
  linarith only [block_bound H ha hb]

end
end Conditioning.Arrival
