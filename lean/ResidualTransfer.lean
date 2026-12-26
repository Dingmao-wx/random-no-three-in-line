import CoreComparison

/-! Transferring comparison from a residual statistic to the full sum. -/
namespace Conditioning.Stein
open Finset Real Filter Topology Decouple
noncomputable section
variable {α β : Type*} [Fintype α] {p : ℝ}

theorem avg_swap (p : ℝ) (f : Finset α → Finset α → ℝ) :
    avg p univ (fun s => avg p univ (f s)) =
    avg p univ (fun t => avg p univ (fun s => f s t)) := by
  simp only [avg,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

variable [DecidableEq α]
theorem avg_bound (hp : 0 ≤ p) (hu : p ≤ 1) {b : ℝ} {f : Finset α → ℝ}
    (h : ∀ s, |f s| ≤ b) : |avg p univ f| ≤ b :=
  (avg_abs hp hu _).trans ((avg_mono hp hu (fun s _ => h s)).trans_eq (avg_const p b univ))

def Translation (p : ℝ) (r : Finset α → ℕ) (a b : ℝ) :=
  ∀ (g : ℕ → ℝ), (∀ i, |g i| ≤ 1) → ∀ i j : ℕ,
    |avg p univ (fun s => g (r s + i)) - avg p univ (fun s => g (r s + j))| ≤
      a * |(i:ℝ)-j| + b

variable {r : Finset α → ℕ} {V : Finset α → β} {Q : (β → ℝ) → ℝ} {a b e : ℝ}

def Comparison (p : ℝ) (r : Finset α → ℕ) (V : Finset α → β) (Q : (β → ℝ) → ℝ) (e : ℝ) :=
  ∀ (h : ℕ → β → ℝ), (∀ i v, |h i v| ≤ 1) →
    |avg p univ (fun s => h (r s) (V s)) - avg p univ (fun s => Q (h (r s)))| ≤ e

theorem forget_residual (hc : Comparison p r V Q e)
    {g : β → ℝ} (hg : ∀ v, |g v| ≤ 1) :
    |avg p univ (fun s => g (V s)) - Q g| ≤ e := by
  simpa only [avg_const] using hc (fun _ => g) (fun _ => hg)

theorem independent_copy (hp : 0 ≤ p) (hu : p ≤ 1) (hc : Comparison p r V Q e)
    {h : ℕ → β → ℝ} (hh : ∀ i v, |h i v| ≤ 1) :
    |avg p univ (fun s => h (r s) (V s)) -
      avg p univ (fun t => avg p univ (fun s => h (r s) (V t)))| ≤ 2*e := by
  rw [avg_swap p (fun t s => h (r s) (V t)),two_mul]
  refine (abs_sub_le _ (avg p univ fun s => Q (h (r s))) _).trans
    (add_le_add (hc h hh) ?_)
  rw [abs_sub_comm,avg_sub]
  exact avg_bound hp hu (fun s => forget_residual hc (hh (r s)))

theorem replace_offset (hp : 0 ≤ p) (hu : p ≤ 1) (hc : Comparison p r V Q e)
    (ht : Translation p r a b) (D : β → ℕ) (j : ℕ)
    {h : ℕ → β → ℝ} (hh : ∀ i v, |h i v| ≤ 1) :
    |avg p univ (fun s => h (r s + D (V s)) (V s)) -
      avg p univ (fun s => avg p univ (fun t => h (r s + j) (V t)))| ≤
      2*e + (a * avg p univ (fun s => |(D (V s):ℝ)-j|) + b) := by
  have h₁ := independent_copy hp hu hc (h := fun i v => h (i + D v) v) (fun _ _ => hh _ _)
  refine (abs_sub_le _ _ _).trans (add_le_add h₁ ?_)
  rw [avg_swap p (fun s t => h (r s+j) (V t)),avg_sub]
  refine (avg_abs hp hu _).trans (le_trans (avg_mono hp hu
    (fun t _ => ht (fun k => h k (V t)) (fun _ => hh _ _) (D (V t)) j)) ?_)
  have he := avg_linear p univ a 1 (fun s => |(D (V s):ℝ)-j|) (fun _ => b)
  simp only [avg_const,one_mul] at he
  exact he.le

theorem transfer_sum (hp : 0 ≤ p) (hu : p ≤ 1) (hc : Comparison p r V Q e)
    (ht : Translation p r a b) (D : β → ℕ) (j : ℕ)
    (hq : ∀ g, (∀ v, |g v| ≤ 1) → |Q g| ≤ 1) :
    Comparison p (fun s => r s + D (V s)) V Q
      (5*e + 2*(a * avg p univ (fun s => |(D (V s):ℝ)-j|) + b)) := by
  intro h hh
  have h₁ := replace_offset hp hu hc ht D j hh
  have h₂ := replace_offset hp hu hc ht D j (h := fun i _ => Q (h i))
    (fun i _ => hq _ (hh i))
  simp only [avg_const] at h₂
  have h₃ : |avg p univ (fun s => avg p univ (fun t => h (r s + j) (V t))) -
      avg p univ (fun s => Q (h (r s + j)))| ≤ e := by
    rw [avg_sub]
    exact avg_bound hp hu fun s => forget_residual hc (hh (r s + j))
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith only [h₁,h₂,h₃]

end
end Conditioning.Stein
