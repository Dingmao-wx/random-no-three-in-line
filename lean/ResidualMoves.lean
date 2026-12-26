import ResidualTransfer

/-! Endpoint control for integer translations. Flows carry sample probabilities. -/
namespace Conditioning.Stein
open Finset Real Filter Topology Decouple
noncomputable section

def intervalTest (g : ℕ → ℝ) (j m r : ℕ) := ∑ i ∈ range m, g (r + j + i)

theorem interval_bound {g : ℕ → ℝ} (hg : ∀ i, |g i| ≤ 1) (j m r : ℕ) :
    |intervalTest g j m r| ≤ m := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun _ _ => hg _)).trans_eq ?_)
  simp

theorem interval_step (g : ℕ → ℝ) (j m r : ℕ) :
    intervalTest g j m (r+1) - intervalTest g j m r = g (r + (j+m)) - g (r+j) := by
  have he := sum_range_succ' (fun i => g (r+j+i)) m
  rw [sum_range_succ] at he
  unfold intervalTest
  simp only [show r+1+j = r+j+1 by omega,add_assoc,add_comm 1]
  simpa only [add_zero,add_assoc] using
    (show (∑ i ∈ range m, g (r+j+(i+1))) - ∑ i ∈ range m, g (r+j+i) =
      g (r+j+m) - g (r+j) from by simp only [add_zero] at he; linarith)

theorem interval_lip {g : ℕ → ℝ} (hg : ∀ i, |g i| ≤ 1) (j m x y : ℕ) :
    |intervalTest g j m x - intervalTest g j m y| ≤ 2 * |(x:ℝ)-y| := by
  have h (u v : ℕ) (hu : u ≤ v) :
      |intervalTest g j m v - intervalTest g j m u| ≤ 2 * ((v:ℝ)-u) := by
    induction v, hu using Nat.le_induction with
    | base => simp
    | succ v hv ih =>
      refine (abs_sub_le _ (intervalTest g j m v) _).trans ?_
      rw [interval_step,Nat.cast_succ]
      linarith only [ih,(abs_sub (g (v + (j+m))) (g (v+j))).trans
        (add_le_add (hg _) (hg _))]
  rcases le_total y x with h'|h'
  · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h' : (y:ℝ) ≤ x))]
    exact h y x h'
  · rw [abs_sub_comm,abs_sub_comm (x:ℝ),abs_of_nonneg (sub_nonneg.mpr
      (Nat.cast_le.mpr h' : (x:ℝ) ≤ y))]
    exact h x y h'

variable {α : Type*} [Fintype α]
abbrev Flow (α : Type*) := Finset α → Finset α → ℝ

def imbalance (p : ℝ) (q : Flow α) :=
  ∑ s ∈ (univ : Finset α).powerset,
    (|(∑ t ∈ (univ : Finset α).powerset, q s t) - bernWeight univ p s| +
    |(∑ t ∈ (univ : Finset α).powerset, q t s) - bernWeight univ p s|)

def displacement (r : Finset α → ℕ) (q : Flow α) :=
  ∑ s ∈ (univ : Finset α).powerset, ∑ t ∈ (univ : Finset α).powerset,
    q s t * |(r t:ℝ) - ↑(r s + 1)|

theorem flow_bound {p : ℝ} {r : Finset α → ℕ} (q : Flow α) (hq : ∀ s t, 0 ≤ q s t)
    {g : ℕ → ℝ} (hg : ∀ i, |g i| ≤ 1) (j m : ℕ) :
    |avg p univ (fun s => g (r s + (j+m))) - avg p univ (fun s => g (r s+j))| ≤
      imbalance p q * m + 2 * displacement r q := by
  let U := (univ : Finset α).powerset
  let f := intervalTest g j m
  let w := bernWeight (univ : Finset α) p
  let a := fun s => ∑ t ∈ U, q s t
  let b := fun s => ∑ t ∈ U, q t s
  have he : avg p univ (fun s => g (r s + (j+m))) - avg p univ (fun s => g (r s+j)) =
      (∑ s ∈ U, ((w s-a s)*f (r s+1) + (b s-w s)*f (r s))) +
      ∑ s ∈ U, ∑ t ∈ U, q s t * (f (r s+1) - f (r t)) := by
    have hs : (∑ s ∈ U, ∑ t ∈ U, q s t * (f (r s+1) - f (r t))) =
        (∑ s ∈ U, a s * f (r s+1)) - ∑ t ∈ U, b t * f (r t) := by
      simp only [a,b,mul_sub,sum_sub_distrib,sum_mul]
      congr 1
      exact sum_comm
    rw [hs,← sum_sub_distrib,← sum_add_distrib,avg_sub]
    refine sum_congr rfl fun s _ => ?_
    dsimp only
    rw [← interval_step]
    change w s * (f (r s+1) - f (r s)) = _
    ring
  rw [he,imbalance,displacement,sum_mul,mul_sum]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)
    rw [add_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_sub_comm (w s)]
      exact mul_le_mul_of_nonneg_left (interval_bound hg _ _ _) (abs_nonneg _)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (interval_bound hg _ _ _) (abs_nonneg _)
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => ?_)
    rw [abs_mul,abs_of_nonneg (hq s t),abs_sub_comm,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (interval_lip hg _ _ _ _) (hq s t)

theorem flow_translation (p : ℝ) (r : Finset α → ℕ) (q : Flow α) (hq : ∀ s t, 0 ≤ q s t) :
    Translation p r (imbalance p q) (2 * displacement r q) := by
  intro g hg i j
  have h (x y : ℕ) (hy : y ≤ x) :
      |avg p univ (fun s => g (r s + x)) - avg p univ (fun s => g (r s + y))| ≤
      imbalance p q * |(x:ℝ)-y| + 2 * displacement r q := by
    have he := flow_bound (p := p) (r := r) q hq hg y (x-y)
    rwa [Nat.add_sub_of_le hy,Nat.cast_sub hy,← abs_of_nonneg
      (sub_nonneg.mpr (Nat.cast_le.mpr hy : (y:ℝ) ≤ x))] at he
  rcases le_total j i with he|he
  · exact h i j he
  · rw [abs_sub_comm,abs_sub_comm (i:ℝ)]
    exact h j i he

end
end Conditioning.Stein
