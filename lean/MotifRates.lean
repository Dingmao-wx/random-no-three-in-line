import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Finite entropy and pair constraints, Proposition 6.1. -/
open Finset
namespace Conditioning.MotifRates
noncomputable section

theorem tangent {x v : ℝ} (hx : 0 ≤ x) (hv : 0 < v) :
    x * (1 + Real.log v) - v ≤ x * Real.log x := by
  rcases hx.eq_or_lt with h | h
  · rw [← h]
    simpa using hv.le
  have hl := Real.log_le_sub_one_of_pos (div_pos hv h)
  rw [Real.log_div hv.ne' h.ne'] at hl
  have hm := mul_le_mul_of_nonneg_left hl h.le
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ h.ne'] at hm
  linarith

variable {V Ω : Type*} [Fintype V] [Fintype Ω]
def mass (x : V → ℝ) := ∑ i, x i
def energy (x : V → ℝ) := ∑ i, x i * Real.log (x i)
def pairs (x : V → ℝ) := mass x ^ 2 - ∑ i, x i ^ 2
def positive (x : V → ℝ) : Finset V := univ.filter fun i => 0 < x i

theorem remainder_sq {x : V → ℝ} (hx : ∀ i, 0 ≤ x i)
    (j : V) (hj : ∀ i, x i ≤ x j) : (mass x - x j)^2 ≤ pairs x := by
  have h : ∑ i, x i ^ 2 ≤ mass x * x j := by
    unfold mass
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    rw [sq]
    exact mul_le_mul_of_nonneg_left (hj i) (hx i)
  have hs : x j ≤ mass x := single_le_sum (f := x) (fun i _ => hx i) (mem_univ j)
  unfold pairs
  nlinarith [mul_le_mul_of_nonneg_right hs (hx j)]

theorem row_energy {x : V → ℝ} (hx : ∀ i, 0 ≤ x i)
    {d a : ℝ} (hd : 0 < d) (ha : 0 < a) (hc : ((positive x).card : ℝ) ≤ a)
    (j : V) : mass x * (1 + Real.log (d/2)) - (mass x - x j) * Real.log a - d ≤
      energy x := by
  classical
  let v := d/2/a
  have hv : 0 < v := by unfold v; positivity
  have hl : Real.log v = Real.log (d/2) - Real.log a :=
    Real.log_div (by positivity) ha.ne'
  have h (i : V) :
      x i * (1 + Real.log v) - (if i ∈ positive x then v else 0) +
        (if j = i then x i * Real.log a - d/2 else 0) ≤ x i * Real.log (x i) := by
    by_cases he : j = i
    · rw [if_pos he,hl]
      have ht := tangent (hx i) (show 0 < d/2 by positivity)
      split <;> linarith
    rw [if_neg he,add_zero]
    by_cases hi : 0 < x i
    · simpa [positive,hi] using tangent hi.le hv
    · have hz : x i = 0 := le_antisymm (le_of_not_gt hi) (hx i)
      simp [positive,hz]
  have H := sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, Fintype.sum_ite_eq] at H
  have eq : ∑ i, (if i ∈ positive x then v else 0) = ((positive x).card : ℝ) * v := by
    rw [← sum_filter]
    simp
  rw [eq,hl] at H
  have hb : ((positive x).card : ℝ) * v ≤ d/2 := by
    apply (mul_le_mul_of_nonneg_right hc hv.le).trans_eq
    exact mul_div_cancel₀ _ ha.ne'
  unfold mass energy
  linarith

theorem weighted_square {w : Ω → ℝ} (hw : ∀ u, 0 ≤ w u) (ht : ∑ u, w u = 1)
    (y : Ω → ℝ) : (∑ u, w u * y u)^2 ≤ ∑ u, w u * y u ^ 2 := by
  let z := ∑ u, w u * y u
  have h := sum_nonneg (s := univ) fun u _ => mul_nonneg (hw u) (sq_nonneg (y u - z))
  have he (u : Ω) : w u * (y u - z)^2 =
      w u * y u ^ 2 - (w u * y u) * (2 * z) + w u * z ^ 2 := by ring
  simp_rw [he] at h
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, ht] at h
  change 0 ≤ _ - z * (2 * z) + 1 * z ^ 2 at h
  change z^2 ≤ _
  linarith

variable {w : Ω → ℝ} {X : Ω → V → ℝ}

theorem mean_mass (hm : ∀ i, ∑ u, w u * X u i = 1) :
    ∑ u, w u * mass (X u) = (Fintype.card V : ℝ) := by
  simp_rw [mass, mul_sum]
  rw [sum_comm]
  simp [hm]

theorem mean_pairs [DecidableEq V] :
    ∑ u, w u * pairs (X u) =
      ∑ i, ∑ j, if i = j then 0 else ∑ u, w u * (X u i * X u j) := by
  have he (i j : V) : (if i = j then 0 else ∑ u, w u * (X u i * X u j)) =
      (∑ u, w u * (X u i * X u j)) - (if i = j then ∑ u, w u * X u i ^ 2 else 0) := by
    by_cases h : i = j
    · subst j
      simp [sq]
    · simp [h]
  simp_rw [he, sum_sub_distrib, Fintype.sum_ite_eq]
  unfold pairs
  simp_rw [mul_sub,sum_sub_distrib,mul_sum]
  congr 1
  · simp_rw [mass, sq, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
  · rw [sum_comm]

theorem pair_budget [DecidableEq V] (B : V → V → ℝ)
    (hb : ∀ i j, i ≠ j → ∑ u, w u * (X u i * X u j) ≤ B i j) :
    ∑ u, w u * pairs (X u) ≤ ∑ i, ∑ j, if i = j then 0 else B i j := by
  rw [mean_pairs]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  split
  · exact le_rfl
  · exact hb i j (by assumption)

theorem largest_remainder (hw : ∀ u, 0 ≤ w u) (ht : ∑ u, w u = 1)
    (hx : ∀ u i, 0 ≤ X u i) (j : Ω → V) (hj : ∀ u i, X u i ≤ X u (j u))
    {D : ℝ} (hd : ∑ u, w u * pairs (X u) ≤ D) :
    ∑ u, w u * (mass (X u) - X u (j u)) ≤ Real.sqrt D := by
  have h := weighted_square hw ht (fun u => mass (X u) - X u (j u))
  have he := h.trans ((sum_le_sum fun u _ =>
    mul_le_mul_of_nonneg_left (remainder_sq (hx u) (j u) (hj u)) (hw u)).trans hd)
  exact (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt he)

/-- Finite pair bound in the draft, with an aggregate pair-moment budget. -/
theorem finite_bound [Nonempty V] (hw : ∀ u, 0 ≤ w u) (ht : ∑ u, w u = 1)
    (hx : ∀ u i, 0 ≤ X u i) (hm : ∀ i, ∑ u, w u * X u i = 1)
    {a D : ℝ} (ha : 1 ≤ a) (hc : ∀ u, ((positive (X u)).card : ℝ) ≤ a)
    (hb : ∑ u, w u * pairs (X u) ≤ D) :
    Real.log ((Fintype.card V : ℝ) / 2) - Real.sqrt D / Fintype.card V * Real.log a ≤
      (∑ u, w u * energy (X u)) / Fintype.card V := by
  classical
  let d : ℝ := Fintype.card V
  have hd : 0 < d := by unfold d; positivity
  have h (u : Ω) : ∃ j, ∀ i, X u i ≤ X u j := by
    obtain ⟨j,_,hj⟩ := exists_max_image univ (X u) univ_nonempty
    exact ⟨j,fun i => hj i (mem_univ i)⟩
  choose j hj using h
  have hl := mul_le_mul_of_nonneg_right (largest_remainder hw ht hx j hj hb) (Real.log_nonneg ha)
  have he := sum_le_sum (s := univ) fun u _ => mul_le_mul_of_nonneg_left
    (row_energy (hx u) hd (zero_lt_one.trans_le ha) (hc u) (j u)) (hw u)
  have hmass : ∑ u, w u * mass (X u) = d := mean_mass hm
  simp only [mul_sub, sum_sub_distrib, ← mul_assoc, ← sum_mul, hmass, ht] at he
  change Real.log (d / 2) - Real.sqrt D / d * Real.log a ≤ (∑ u, w u * energy (X u)) / d
  rw [le_div_iff₀ hd, sub_mul, mul_right_comm (Real.sqrt D / d), div_mul_cancel₀ _ hd.ne']
  simp only [mul_sub, sum_sub_distrib, hmass] at hl
  linarith

def independent (H : Finset (Finset V)) (s : Finset V) : Prop :=
  ∀ e ∈ H, ¬ e ⊆ s

omit [Fintype V] in
theorem independent_subset {H : Finset (Finset V)} {s t : Finset V}
    (ht : independent H t) (h : s ⊆ t) : independent H s :=
  fun e he hs => ht e he (Subset.trans hs h)

variable [DecidableEq V]

def cap (H : Finset (Finset V)) (i j : V) : ℝ := by
  classical
  exact if independent H {i,j} then 1 else 0

def orderedPairs (H : Finset (Finset V)) : ℕ := by
  classical
  exact ∑ i : V, (univ.filter fun j => i ≠ j ∧ independent H {i,j}).card

theorem count_pairs (H : Finset (Finset V)) :
    (orderedPairs H : ℝ) = ∑ i : V, ∑ j : V, if i = j then 0 else cap H i j := by
  classical
  unfold orderedPairs
  rw [Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  rw [← sum_boole]
  apply sum_congr rfl
  intro j _
  by_cases h : i = j <;> simp [h,cap]

theorem cap_bound {H : Finset (Finset V)} (hx : ∀ u i, 0 ≤ X u i)
    (hi : ∀ u, independent H (positive (X u)))
    (hb : ∀ i j, i ≠ j → ∑ u, w u * (X u i * X u j) ≤ 1) :
    ∑ u, w u * pairs (X u) ≤ (orderedPairs H : ℝ) := by
  classical
  rw [count_pairs]
  apply pair_budget
  intro i j hij
  unfold cap
  split
  · exact hb i j hij
  rename_i h
  apply le_of_eq
  apply sum_eq_zero
  intro u _
  by_cases hi' : 0 < X u i
  · by_cases hj' : 0 < X u j
    · exfalso
      exact h (independent_subset (hi u) (by
        intro v hv
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl <;> simp [positive,hi',hj']))
    · rw [le_antisymm (le_of_not_gt hj') (hx u j),mul_zero,mul_zero]
  · rw [le_antisymm (le_of_not_gt hi') (hx u i),zero_mul,mul_zero]

/-- Proposition 6.1 for any finite mixture of feasible profiles.
No uniformity restriction or attainment of an infimum is needed. -/
theorem hypergraph [Nonempty V] {H : Finset (Finset V)}
    (hw : ∀ u, 0 ≤ w u) (ht : ∑ u, w u = 1)
    (hx : ∀ u i, 0 ≤ X u i) (hm : ∀ i, ∑ u, w u * X u i = 1)
    (hi : ∀ u, independent H (positive (X u)))
    (hb : ∀ i j, i ≠ j → ∑ u, w u * (X u i * X u j) ≤ 1)
    {a : ℝ} (ha : 1 ≤ a) (hc : ∀ s, independent H s → (s.card : ℝ) ≤ a) :
    Real.log ((Fintype.card V : ℝ) / 2) -
      Real.sqrt (orderedPairs H) / Fintype.card V * Real.log a ≤
      (∑ u, w u * energy (X u)) / Fintype.card V :=
  finite_bound hw ht hx hm ha (fun u => hc _ (hi u)) (cap_bound hx hi hb)

end
end Conditioning.MotifRates
