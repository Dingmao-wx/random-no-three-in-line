import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite comparisons in Sections 7 and 8 of One fractional packing
for weighted hypergraph counts. Indices i, j denote edges, s a subset
constraint and w an outcome. All sums are over finite types or rows. -/

namespace SparseLoads
open Finset
noncomputable section
variable {ι σ Ω : Type*}

/-- A row in (7.5) is redundant at or below the cutoff, given the boxes. -/
theorem drop_row (row : Finset ι) (a z : ι → ℝ) {t cap : ℝ}
    (ht : 0 < t) (box : ∀ i ∈ row, t * z i ≤ a i)
    (small : ∑ i ∈ row, a i ≤ t * cap) :
    ∑ i ∈ row, z i ≤ cap := by
  apply le_of_mul_le_mul_left _ ht
  rw [mul_sum]
  exact (sum_le_sum box).trans small

/-- The surviving rows suffice simultaneously. No assumptions on the
sampling law enter this reduction. -/
theorem prune_iff (rows : σ → Finset ι) (a z : ι → ℝ) (cap : σ → ℝ)
    {t : ℝ} (ht : 0 < t) (box : ∀ i, t * z i ≤ a i) :
    (∀ s, ∑ i ∈ rows s, z i ≤ cap s) ↔
    (∀ s, t * cap s < ∑ i ∈ rows s, a i → ∑ i ∈ rows s, z i ≤ cap s) := by
  refine ⟨fun h s _ => h s, fun h s => ?_⟩
  rcases lt_or_ge (t * cap s) (∑ i ∈ rows s, a i) with hlt | hle
  · exact h s hlt
  · exact drop_row _ a z ht (fun i _ => box i) hle

variable [Fintype ι] [Fintype σ] [Fintype Ω]

/-- The normalized edge prices form a probability distribution. -/
theorem price_sum (y inc : σ → ℝ) {D : ℝ} (hD : 0 < D)
    (h : ∑ s, y s * inc s = D) :
    ∑ s, y s * inc s / D = 1 := by
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, h, mul_inv_cancel₀ hD.ne']

/-- Complementary slackness identifies the mass of each priced row,
including zero prices. Here u j is the incidence of j in this row. -/
theorem price_mass (a z D u : ι → ℝ) {y cap : ℝ}
    (pos : ∀ j, 0 < D j) (stat : ∀ j, a j = z j * D j)
    (tight : y * cap = y * ∑ j, z j * u j) :
    y * cap = ∑ j, a j * (y * u j / D j) := by
  rw [tight, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [stat j]
  have hd := (pos j).ne'
  field_simp
  ring

/-- Any normalized splitting of row masses gives the pair bound.
The support condition only applies where the splitting is positive. -/
theorem pair_bound (a : ι → ℝ) (b : σ → ℝ) (r : ι → σ → ℝ)
    (kernel : σ → ℝ) (g : ι → ℝ) (ha : ∀ j, 0 ≤ a j)
    (hr : ∀ j s, 0 ≤ r j s) (one : ∀ j, ∑ s, r j s = 1)
    (mass : ∀ s, b s = ∑ j, a j * r j s)
    (dom : ∀ j s, 0 < r j s → kernel s ≤ g j) :
    ∑ s, b s * kernel s ≤ ∑ j, a j * g j := by
  simp_rw [mass, sum_mul]
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  calc
    _ ≤ ∑ s, (a j * r j s) * g j := by
      refine sum_le_sum fun s _ => ?_
      rcases (hr j s).eq_or_lt with h | h
      · simp [← h]
      · exact mul_le_mul_of_nonneg_left (dom j s h) (mul_nonneg (ha j) (hr j s))
    _ = _ := by rw [← sum_mul, ← mul_sum, one, mul_one]

/-- Collapse the pair kernel against a fixed row, as in (8.2).
No sign assumption is imposed on the transform coefficients. -/
theorem transform_row (a g : ι → ℝ) (c v : σ → ℝ) (u : ι → σ → ℝ)
    (h : ∀ j, g j = ∑ s, c s * v s * u j s) :
    ∑ j, a j * g j = ∑ s, c s * v s * ∑ j, a j * u j s := by
  simp_rw [h, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun s _ => sum_congr rfl fun j _ => by ring

/-- The second identity of (8.2), with ordered pairs and the diagonal. -/
theorem transform_mass (a : ι → ℝ) (g : ι → ι → ℝ) (c : σ → ℝ) (u : ι → σ → ℝ)
    (h : ∀ i j, g i j = ∑ s, c s * u i s * u j s) :
    ∑ i, a i * ∑ j, a j * g i j = ∑ s, c s * (∑ i, a i * u i s)^2 := by
  let L := fun s => ∑ i, a i * u i s
  calc
    _ = ∑ i, a i * ∑ s, c s * u i s * L s :=
      sum_congr rfl fun i _ => congrArg (a i * ·) (transform_row a (g i) c (u i) u (h i))
    _ = ∑ s, ∑ i, a i * (c s * u i s * L s) := by
      simp_rw [mul_sum]
      rw [sum_comm]
    _ = ∑ s, c s * (∑ i, a i * u i s)^2 := by
      refine sum_congr rfl fun s _ => ?_
      calc
        _ = ∑ i, c s * L s * (a i * u i s) := sum_congr rfl fun i _ => by ring
        _ = _ := by rw [← mul_sum]; dsimp [L]; ring

/-- The pair condition bounds the deterministic pair sum by a conditional
expectation. Here f i w is a normalized edge inclusion density. -/
theorem conditional_bound (a g : ι → ℝ) (p : Ω → ℝ) (f : ι → Ω → ℝ)
    (v : Ω → ℝ) (K : ℝ) (ha : ∀ j, 0 ≤ a j)
    (h : ∀ j, g j ≤ K * ∑ w, (p w * v w) * f j w) :
    ∑ j, a j * g j ≤ K * ∑ w, (p w * v w) * ∑ j, a j * f j w := by
  calc
    _ ≤ ∑ j, a j * (K * ∑ w, (p w * v w) * f j w) :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (ha j)
    _ = _ := by
      simp_rw [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun w _ => sum_congr rfl fun j _ => by ring

/-- Equation (8.1) with q = r + 1, including all real r ≥ 1 and zero counts.
The score bound is the only input needed from the optimization. -/
theorem moment_bound (a D : ι → ℝ) (p Z : Ω → ℝ) (f : ι → Ω → ℝ)
    {K r : ℝ} (hK : 0 ≤ K) (hr : 1 ≤ r)
    (ha : ∀ i, 0 ≤ a i) (hd : ∀ i, 0 ≤ D i)
    (hp : ∀ w, 0 ≤ p w) (hf : ∀ i w, 0 ≤ f i w)
    (one : ∀ i, ∑ w, p w * f i w = 1)
    (count : ∀ w, ∑ i, a i * f i w = Z w)
    (bound : ∀ i, D i ≤ K * ∑ w, (p w * f i w) * Z w) :
    ∑ i, a i * D i ^ r ≤ K ^ r * ∑ w, p w * Z w ^ (r + 1) := by
  have hz (w : Ω) : 0 ≤ Z w := by
    rw [← count]
    exact sum_nonneg fun i _ => mul_nonneg (ha i) (hf i w)
  have hr0 : 0 ≤ r := le_trans zero_le_one hr
  have step (i : ι) : D i ^ r ≤ K ^ r * ∑ w, (p w * f i w) * Z w ^ r := by
    have hj := (convexOn_rpow hr).map_sum_le (p := Z)
      (fun w _ => mul_nonneg (hp w) (hf i w)) (one i) (fun w _ => hz w)
    simp only [smul_eq_mul] at hj
    refine (Real.rpow_le_rpow (hd i) (bound i) hr0).trans ?_
    rw [Real.mul_rpow hK (sum_nonneg fun w _ =>
      mul_nonneg (mul_nonneg (hp w) (hf i w)) (hz w))]
    exact mul_le_mul_of_nonneg_left hj (Real.rpow_nonneg hK _)
  calc
    _ ≤ ∑ i, a i * (K ^ r * ∑ w, (p w * f i w) * Z w ^ r) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (step i) (ha i)
    _ = _ := by
      simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun w _ => ?_
      calc
        _ = ∑ i, K ^ r * (p w * Z w ^ r) * (a i * f i w) :=
          sum_congr rfl fun i _ => by ring
        _ = _ := by
          rw [← mul_sum, count, Real.rpow_add_of_nonneg (hz w) hr0 zero_le_one, Real.rpow_one]
          ring

/-- First assertion of Proposition 8.1. The incidence u is in [0,1].
For sets take meet i j = π(i ∩ j) and cap s = π(s). Only monotonicity
on common subsets is required, without a condition on unions. -/
theorem score_le_pairs (a z D : ι → ℝ) (y cap : σ → ℝ)
    (u : ι → σ → ℝ) (meet : ι → ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hd : ∀ i, 0 < D i)
    (hy : ∀ s, 0 ≤ y s) (hc : ∀ s, 0 < cap s)
    (hu : ∀ i s, u i s ∈ Set.Icc (0 : ℝ) 1)
    (hm : ∀ i j, 0 < meet i j)
    (common : ∀ i j s, 0 < u i s → 0 < u j s → meet i j ≤ cap s)
    (stat : ∀ i, a i = z i * D i)
    (price : ∀ i, ∑ s, y s * u i s = D i)
    (tight : ∀ s, y s * cap s = y s * ∑ j, z j * u j s)
    (i : ι) : D i ≤ ∑ j, a j * (1 / meet i j) := by
  let r := fun j s => y s * u j s / D j
  have hdom (j : ι) (s : σ) (h : 0 < r j s) : u i s / cap s ≤ 1 / meet i j := by
    by_cases hi : 0 < u i s
    · have hj : 0 < u j s := by
        by_contra! hh
        have he := le_antisymm hh (hu j s).1
        simp [r, he] at h
      exact (div_le_div_of_nonneg_right (hu i s).2 (hc s).le).trans
        (one_div_le_one_div_of_le (hm i j) (common i j s hi hj))
    · exact (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hi) (hc s).le).trans
        (div_nonneg zero_le_one (hm i j).le)
  calc
    D i = ∑ s, y s * cap s * (u i s / cap s) := by
      rw [← price i]
      refine sum_congr rfl fun s _ => ?_
      have hne := (hc s).ne'
      field_simp
      ring
    _ ≤ _ := pair_bound a (fun s => y s * cap s) r _ _ ha
      (fun j s => div_nonneg (mul_nonneg (hy s) (hu j s).1) (hd j).le)
      (fun j => price_sum y (u j) (hd j) (price j))
      (fun s => price_mass a z D (fun j => u j s) hd stat (tight s)) hdom

/-- Chain the price identities, overlap comparison and conditional Jensen
in one statement. The hypothesis pair is on normalized inclusion densities. -/
theorem moment_from_prices (a z D : ι → ℝ) (y cap : σ → ℝ)
    (u : ι → σ → ℝ) (meet : ι → ι → ℝ)
    (p Z : Ω → ℝ) (f : ι → Ω → ℝ) {K r : ℝ}
    (hK : 0 ≤ K) (hr : 1 ≤ r)
    (ha : ∀ i, 0 ≤ a i) (hd : ∀ i, 0 < D i)
    (hy : ∀ s, 0 ≤ y s) (hc : ∀ s, 0 < cap s)
    (hu : ∀ i s, u i s ∈ Set.Icc (0 : ℝ) 1)
    (hm : ∀ i j, 0 < meet i j)
    (common : ∀ i j s, 0 < u i s → 0 < u j s → meet i j ≤ cap s)
    (stat : ∀ i, a i = z i * D i)
    (price : ∀ i, ∑ s, y s * u i s = D i)
    (tight : ∀ s, y s * cap s = y s * ∑ j, z j * u j s)
    (hp : ∀ w, 0 ≤ p w) (hf : ∀ i w, 0 ≤ f i w)
    (one : ∀ i, ∑ w, p w * f i w = 1)
    (count : ∀ w, ∑ i, a i * f i w = Z w)
    (pair : ∀ i j, 1 / meet i j ≤ K * ∑ w, (p w * f i w) * f j w) :
    ∑ i, a i * D i ^ r ≤ K ^ r * ∑ w, p w * Z w ^ (r + 1) := by
  apply moment_bound a D p Z f hK hr ha (fun i => (hd i).le) hp hf one count
  intro i
  have h := conditional_bound a (fun j => 1 / meet i j) p f (f i) K ha (pair i)
  simp_rw [count] at h
  exact (score_le_pairs a z D y cap u meet ha hd hy hc hu hm common stat price tight i).trans h

end
end SparseLoads
