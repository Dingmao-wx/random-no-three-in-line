import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Joint isolation on uniform slices, Section 12. -/
namespace SliceLaw.Rare
open Finset
noncomputable section

/-- The four conditional masses refer to neither neighbourhood hit,
    first only, second only, and both hit. -/
def separate (p a b c d : ℝ) := a + (b+c)*(1-p) + d*(1-p)^2
def shared (p a b c d : ℝ) := a + (b+c+d)*(1-p)

theorem merge_ratio {p a b c d : ℝ} (h : 0 < separate p a b c d) :
    shared p a b c d / separate p a b c d =
      1 + p*(1-p)*d / separate p a b c d := by
  field_simp
  unfold shared separate
  ring

theorem merge_upper {p a b c d x y : ℝ}
    (hp : 0 ≤ p) (hu : p < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a + b + c + d = 1) (hd : d ≤ p^2*x*y) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    shared p a b c d / separate p a b c d ≤ 1 + p^3*x*y/(1-p) := by
  have h1 : 0 < 1-p := by linarith
  have hl : (1-p)^2 ≤ separate p a b c d := by
    unfold separate
    have h2 : 0 ≤ 2-p := by linarith
    nlinarith only [mul_nonneg ha (mul_nonneg hp h2),
      mul_nonneg (add_nonneg hb hc) (mul_nonneg hp h1.le),
      congrArg (fun t => t*(1-p)^2) h]
  rw [merge_ratio ((sq_pos_of_pos h1).trans_le hl)]
  apply add_le_add_left
  rw [div_le_div_iff₀ ((sq_pos_of_pos h1).trans_le hl) h1]
  calc
    _ ≤ p*(1-p)*(p^2*x*y)*(1-p) := by gcongr
    _ = p^3*x*y*(1-p)^2 := by ring
    _ ≤ _ := by gcongr

/-- Squeezing one slice by averaging to its left and right.
    f is the mass after division by the root inclusion factor. -/
theorem squeeze {ι : Type*} (S : Finset ι) (w f : ι → ℝ) (u : ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hs : 0 < ∑ i ∈ S, w i) :
    ((∀ i ∈ S, f i ≤ u) → (∑ i ∈ S, w i*f i)/(∑ i ∈ S, w i) ≤ u) ∧
    ((∀ i ∈ S, u ≤ f i) → u ≤ (∑ i ∈ S, w i*f i)/(∑ i ∈ S, w i)) := by
  rw [div_le_iff₀ hs, le_div_iff₀ hs, mul_comm u, sum_mul]
  exact ⟨fun h => sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (hw i hi),
    fun h => sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (hw i hi)⟩

/-- Identity for the correction left after fixing the size. -/
theorem correction {c A t m₂ : ℝ} (h : A*c^2 = 1) (hc : 0 < c) :
    Real.exp (c^3*t^2*m₂/2) * Real.exp (-2*t^2/c) =
    Real.exp (c^3*t^2*(m₂-(2*A)^2)/2) := by
  rw [← Real.exp_add]
  congr 1
  field_simp
  linarith only [congrArg (fun z => z^2*t^2) h]

def truncation (k j : ℕ) : ℝ :=
  ∑ i ∈ range (j+1), (-1 : ℝ)^i * k.choose i

theorem partial_sum (k j : ℕ) :
    truncation (k+1) j = (-1:ℝ)^j * k.choose j := by
  unfold truncation
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ, pow_succ]
    push_cast
    ring

theorem bonferroni (k j : ℕ) :
    |truncation k j - (if k = 0 then 1 else 0)| ≤ (k.choose (j+1) : ℝ) := by
  cases k with
  | zero =>
    have h : truncation 0 j = 1 := by
      unfold truncation
      rw [sum_eq_single_of_mem 0 (by simp)]
      · simp
      · intro i _ hi
        rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hi)]
        simp
    simp [h]
  | succ k =>
    rw [partial_sum]
    simp only [Nat.succ_ne_zero, ↓reduceIte, sub_zero, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, Nat.abs_cast, Nat.choose_succ_succ]
    push_cast
    exact le_add_of_nonneg_right (by positivity)

theorem extract_bound {ι : Type*} (S : Finset ι) (w : ι → ℝ) (k : ι → ℕ)
    (j : ℕ) (hw : ∀ i ∈ S, 0 ≤ w i) :
    |(∑ i ∈ S, w i * truncation (k i) j) - ∑ i ∈ S, if k i = 0 then w i else 0| ≤
      ∑ i ∈ S, w i * (k i).choose (j+1) := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i hi
  have h := mul_le_mul_of_nonneg_left (bonferroni (k i) j) (hw i hi)
  rwa [← abs_of_nonneg (hw i hi), ← abs_mul, mul_sub, mul_ite, mul_one, mul_zero,
       abs_of_nonneg (hw i hi)] at h

/-- Relative mass of a slice after prescribing roots. -/
theorem tilted_slice {p r : ℝ} (hp : 0 ≤ p) (hp' : p < 1) (hr : 0 < r)
    (a b : ℕ) :
    let z := 1-p+p*r
    (p*r/z)^a*(1-p*r/z)^b = p^a*(1-p)^b*r^a / z^(a+b) := by
  dsimp
  have h : 0 < 1-p+p*r := by
    have := mul_nonneg hp hr.le
    linarith
  rw [show 1-p*r/(1-p+p*r) = (1-p)/(1-p+p*r) by field_simp]
  rw [div_pow, div_pow, mul_pow, pow_add]
  ring

/-- Summation of lower bounds over disjoint allowed pairs. -/
theorem unblocked_lower {ι : Type*} (S : Finset ι) (cost mass : ι → ℝ)
    (p hit : ℝ) (hi : ∀ i ∈ S, p^2*(1-p*cost i) ≤ mass i)
    (hd : (∑ i ∈ S, mass i) ≤ hit) :
    p^2*((S.card : ℝ)-p*∑ i ∈ S, cost i) ≤ hit := by
  have h := (sum_le_sum hi).trans hd
  simpa only [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] using h

/-- Converting an upper expectation estimate and a bound on the
    negative part into an absolute error. -/
theorem absolute_error {ι : Type*} (S : Finset ι) (w D : ι → ℝ)
    (t a b : ℝ) (hm : ∑ i ∈ S, w i * (D i-t) ≤ a)
    (hn : ∑ i ∈ S, w i * max (t-D i) 0 ≤ b) :
    ∑ i ∈ S, w i * |D i-t| ≤ a + 2*b := by
  refine le_trans (b := (∑ i ∈ S, w i * (D i-t)) +
    2*(∑ i ∈ S, w i * max (t-D i) 0)) ?_ (by linarith)
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rcases le_total (D i) t with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
    exact le_of_eq (by ring)
  · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
    exact le_of_eq (by ring)

end
end SliceLaw.Rare
