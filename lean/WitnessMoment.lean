import WitnessScore

/-! A second application of the insertion inequality controls witness loads. -/
namespace Conditioning.Stein
open Finset Real Decouple
noncomputable section
variable {α : Type*} [DecidableEq α] [Fintype α] {p : ℝ} {K : ℕ}

variable (G : Links α K) (w : Score α)

theorem out_nonneg (hp : 0 ≤ p) (s : Finset α) :
    0 ≤ w.out p s := sum_nonneg fun _ _ => w.mass_pos hp ..

def secondBudget (p : ℝ) := (w.total p)^2 + w.spread p + w.total p

theorem witness_second (hp : 0 ≤ p) (hu : p ≤ 1) (y : α) :
    avg p univ (fun s => ((witnessScore G w y).incoming s)^2) ≤ secondBudget w p := by
  have he : (w.total p)^2 + w.spread p = avg p univ (fun s => (w.out p s)^2) := by
    rw [Score.spread,avg_center p (w.total p) (w.out p) rfl]
    ring
  rw [secondBudget,he]
  refine ((witnessScore G w y).second hp hu).trans (add_le_add ?_ ?_)
  · exact avg_mono hp hu fun s _ =>
      pow_le_pow_left₀ (out_nonneg _ hp _) (witness_out G w hp y s) 2
  · exact avg_mono hp hu fun s _ => witness_out G w hp y s

omit [Fintype α] in
theorem witness_decrease (y : α) (s : Finset α) :
    (witnessScore G w y).incoming (insert y s) ≤ (witnessScore G w y).incoming s := by
  let u := witnessScore G w y
  by_cases hy : y ∈ s
  · rw [insert_eq_of_mem hy]
  change u.incoming _ ≤ u.incoming _
  have he : u.val y (insert y s) = 0 := by simp [u,witnessScore,G.empty]
  rw [Score.incoming,sum_insert hy,he,zero_add,Score.incoming]
  exact sum_le_sum fun z _ => u.anti z (subset_insert ..)

def loadSum (s : Finset α) := ∑ y ∈ s, ((witnessScore G w y).incoming s)^2

theorem witness_average (hp : 0 ≤ p) (hu : p ≤ 1) :
    avg p univ (loadSum G w) ≤ (Fintype.card α:ℝ) * (p * secondBudget w p) := by
  let f := fun (y : α) (s : Finset α) => ((witnessScore G w y).incoming s)^2
  have he (s : Finset α) : loadSum G w s = ∑ y, mark {y} (f y) s := by
    simp only [mark,singleton_subset_iff,← sum_filter,loadSum,f]
    simp
  have ha : avg p univ (loadSum G w) = ∑ y, avg p univ (mark {y} (f y)) := by
    simp only [avg,he,mul_sum]
    exact sum_comm
  rw [ha,← card_univ,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun y _ => ?_
  rw [force_one (mem_univ y)]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (witness_second G w hp hu y)) hp
  refine avg_mono hp hu fun s _ =>
    pow_le_pow_left₀ ?_ (witness_decrease G w y s) 2
  exact sum_nonneg fun _ _ => (witnessScore G w y).pos ..

end
end Conditioning.Stein
