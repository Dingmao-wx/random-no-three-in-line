import UniformOrder

/-! Exact exchangeability of a marked rank in a prefix of a random ordering. -/
namespace Conditioning.Arrival
open Finset Slices
noncomputable section
open scoped Classical
variable {α : Type*} [Fintype α] [DecidableEq α] {i j m : ℕ}


theorem expect_mono {f g : Ranking α → ℝ} (h : ∀ σ, f σ ≤ g σ) :
    expect f ≤ expect g :=
  div_le_div_of_nonneg_right (sum_le_sum fun σ _ => h σ) (Nat.cast_nonneg _)

theorem expect_add (f g : Ranking α → ℝ) :
    expect (fun σ => f σ + g σ) = expect f + expect g := by
  rw [expect,expect,expect,sum_add_distrib,add_div]

theorem expect_sum (s : Finset ℕ) (f : Ranking α → ℕ → ℝ) :
    expect (fun σ => ∑ k ∈ s, f σ k) = ∑ k ∈ s, expect (fun σ => f σ k) := by
  unfold expect
  rw [sum_comm]
  simp only [div_eq_mul_inv,sum_mul]

variable (H : Finset (Finset α))

def score (σ : Ranking α) (m i : ℕ) :=
  ∑ x ∈ iso H (firstSet σ m), if (σ x).val = i then (1:ℝ) else 0

def birth (σ : Ranking α) (i : ℕ) := score H σ (i+1) i

def rate (m : ℕ) :=
  slice (univ : Finset α) m (fun s => ((iso H s).card:ℝ)) / m

theorem score_total (σ : Ranking α) (m : ℕ) :
    (∑ i ∈ range m, score H σ m i) = (iso H (firstSet σ m)).card := by
  unfold score
  rw [sum_comm]
  refine Eq.trans ?_ (show (∑ _ ∈ iso H (firstSet σ m), (1:ℝ)) = _ by simp)
  apply sum_congr rfl
  intro x hx
  rw [sum_ite_eq,if_pos (mem_range.mpr (prefix_mem.mp (mem_sdiff.mp hx).1))]

theorem score_exchange (hi : i < m) (hj : j < m) (hm : m ≤ Fintype.card α) :
    expect (fun σ => score H σ m i) = expect (fun σ => score H σ m j) := by
  let a : Fin (Fintype.card α) := ⟨i,hi.trans_le hm⟩
  let b : Fin (Fintype.card α) := ⟨j,hj.trans_le hm⟩
  let τ := Equiv.swap a b
  let E : Equiv.Perm (Ranking α) := (Equiv.refl α).equivCongr τ
  rw [expect,expect]
  apply congrArg (fun z : ℝ => z / Fintype.card (Ranking α))
  refine Fintype.sum_equiv E _ _ (fun σ => ?_)
  have he (x : α) : E σ x = τ (σ x) := rfl
  have hs : firstSet (E σ) m = firstSet σ m := by
    ext x
    rw [prefix_mem,prefix_mem,he]
    unfold τ
    rw [Equiv.swap_apply_def]
    split
    · rename_i hh
      simp [hh,a,b,hi,hj]
    · split
      · rename_i hh
        simp [hh,a,b,hi,hj]
      · rfl
  rw [score,score,hs]
  apply sum_congr rfl
  intro x _
  have h : (E σ x).val = j ↔ (σ x).val = i := by
    change (E σ x).val = b.val ↔ (σ x).val = a.val
    rw [← Fin.ext_iff,← Fin.ext_iff,he]
    exact ⟨fun hh => τ.injective (hh.trans (Equiv.swap_apply_left a b).symm),
      fun hh => hh.symm ▸ Equiv.swap_apply_left a b⟩
  simp only [h]

theorem birth_rate (hi : i < Fintype.card α) :
    expect (fun σ => birth H σ i) = rate H (i+1) := by
  have he := expect_sum (range (i+1)) (fun σ => score H σ (i+1))
  simp_rw [score_total] at he
  rw [prefix_average (show i+1 ≤ Fintype.card α from hi) (fun s => ((iso H s).card:ℝ))] at he
  rw [rate,eq_div_iff (by positivity : ((i+1:ℕ):ℝ) ≠ 0),he,mul_comm]
  refine Eq.trans (show ((i+1:ℕ):ℝ) * expect (fun σ => birth H σ i) =
    ∑ _ ∈ range (i+1), expect (fun σ => birth H σ i) by simp) ?_
  exact sum_congr rfl fun k hk => score_exchange H (Nat.lt_succ_self i) (mem_range.mp hk) hi

theorem birth_nn (σ : Ranking α) (i : ℕ) : 0 ≤ birth H σ i :=
  sum_nonneg fun _ _ => by split <;> norm_num

theorem isolated_deletion : Deletion (fun s => ((iso H s).card:ℝ)) := by
  simpa only [Slices.count,univ_inter] using count_deletion H univ

theorem rate_nn (j : ℕ) : 0 ≤ rate H j := by
  unfold rate slice
  positivity

theorem rate_anti (hi : 0 < i) (hij : i ≤ j) (hj : j ≤ Fintype.card α) :
    rate H j ≤ rate H i := by
  have hp := hi.trans_le hij
  rw [rate,rate,div_le_div_iff₀ (by positivity) (by positivity),mul_comm,mul_comm _ (j:ℝ)]
  exact (isolated_deletion H).compare hij (by rw [card_univ]; exact hj)

end
end Conditioning.Arrival
