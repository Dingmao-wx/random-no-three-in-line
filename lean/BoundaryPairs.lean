import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Finite inequalities for pair tests and information transfer. No asymptotic estimates are assumed
by the finite comparison lemmas. The numerical bound uses the ratio in Section 1. -/
noncomputable section
namespace BoundaryPairs
open Finset Real

/-- The coefficient of the oblique term at m=n. -/
theorem height_fraction : (43:ℝ)/200 < 2*(6/π^2)-1 := by
  have hp : π^2 < (3.1416:ℝ)^2 := by
    nlinarith [pi_pos, pi_lt_d4]
  have h : (243:ℝ)/400 < 6/π^2 := by
    apply (lt_div_iff₀ (by positivity : 0 < π^2)).2
    linarith
  linarith

/-- Conditional only on the lower bound for the integrated squared density. -/
theorem axial_share (G : ℝ) (hG : 1 ≤ G) :
    (1-exp 1/4)/(1-exp 1/4+2*(2*(6/π^2)-1)*G) < (43:ℝ)/100 := by
  have hp : 0 < 1-exp 1/4 := by linarith [exp_one_lt_d9]
  have hq : 1-exp 1/4 < (321:ℝ)/1000 := by linarith [exp_one_gt_d9]
  have ho : (43:ℝ)/100 < 2*(2*(6/π^2)-1)*G := by
    nlinarith [height_fraction]
  apply (div_lt_iff₀ (by linarith : 0 < 1-exp 1/4+2*(2*(6/π^2)-1)*G)).2
  linarith

variable {ι : Type*}

/-- If an event characterizes the empty list, its discrepancy bounds TV below.
The only loss comes from positive discrepancies in the wrong direction. -/
theorem list_test (s : Finset ι) (P Q : ι → ℝ) (p0 q0 : ℝ)
    (hp : p0 + ∑ i ∈ s, P i = 1) (hq : q0 + ∑ i ∈ s, Q i = 1)
    (h0 : p0 ≤ q0) (err : ι → ℝ) (he : ∀ i ∈ s, 0 ≤ err i)
    (h : ∀ i ∈ s, Q i ≤ P i + err i) :
    let tv := (|p0-q0| + ∑ i ∈ s, |P i-Q i|)/2
    q0-p0 ≤ tv ∧ tv ≤ q0-p0 + ∑ i ∈ s, err i := by
  dsimp
  rw [abs_of_nonpos (sub_nonpos.mpr h0)]
  have hl : (∑ i ∈ s, (P i-Q i)) ≤ ∑ i ∈ s, |P i-Q i| :=
    sum_le_sum fun i _ => le_abs_self _
  have hu : (∑ i ∈ s, |P i-Q i|) ≤ ∑ i ∈ s, (P i-Q i+2*err i) := by
    apply sum_le_sum
    intro i hi
    rw [abs_le]
    constructor <;> linarith [he i hi, h i hi]
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib] at hu
  rw [sum_sub_distrib] at hl
  constructor <;> linarith

/-- Bound the discrepancy at one singleton list by the mass of larger
lists containing that pair under the reference law. -/
theorem singleton_error (p q P Q : ℝ) (h : q+Q ≤ p+P) (hq : 0 ≤ Q) :
    q ≤ p+P := by linarith

theorem discarded_mass (s : Finset ι) (j : ι → ℕ) (p : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hj : ∀ i ∈ s, 2 ≤ j i) :
    (∑ i ∈ s, p i * (j i : ℝ)) ≤ ∑ i ∈ s, p i * ((j i : ℝ)*((j i : ℝ)-1)) := by
  apply sum_le_sum
  intro i hi
  have hj' : (2:ℝ) ≤ j i := by exact_mod_cast hj i hi
  apply mul_le_mul_of_nonneg_left _ (hp i hi)
  nlinarith

/-- Sum the coordinate losses against the row masses of a pair test. -/
theorem row_loss (s : Finset ι) (N : ι → Finset ι) (r p : ι → ℝ) (D : ℝ)
    (hp : ∀ x ∈ s, 0 ≤ r x) (hd : ∀ x ∈ s, ∑ y ∈ N x, p y ≤ D) :
    (∑ x ∈ s, ∑ y ∈ N x, r x * p y) ≤ D * ∑ x ∈ s, r x := by
  rw [mul_comm D, sum_mul]
  apply sum_le_sum
  intro i hi
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (hd i hi) (hp i hi)

/-- On the complement of the rare event, log-density control suffices for
a lower bound on the probability surplus. The weights need not sum to one. -/
theorem complement_surplus (s : Finset ι) (r z : ι → ℝ) (c : ℝ)
    (hr : ∀ i ∈ s, 0 ≤ r i) (hz : ∀ i ∈ s, 0 < z i) :
    c * (∑ i ∈ s, r i) - (∑ i ∈ s, r i * |log (z i) - c|) ≤
    ∑ i ∈ s, r i * (z i - 1) := by
  rw [mul_sum, ← sum_sub_distrib]
  apply sum_le_sum
  intro i hi
  rw [mul_comm c, ← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (hr i hi)
  linarith [log_le_sub_one_of_pos (hz i hi), neg_le_abs (log (z i)-c)]

/-- Probability of at least one successful independent trial. -/
theorem union_cost (s : Finset ι) (k : ι → ℝ)
    (h : ∀ i ∈ s, k i ∈ Set.Icc (0:ℝ) 1) :
    1 - (∏ i ∈ s, (1-k i)) ≤ ∑ i ∈ s, k i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hs : ∀ i ∈ s, k i ∈ Set.Icc (0:ℝ) 1 :=
      fun i hi => h i (mem_insert_of_mem hi)
    have ht := (h x (mem_insert_self x s)).1
    have hu : (∏ i ∈ s, (1-k i)) ≤ 1 := by
      apply prod_le_one
      · exact fun i hi => sub_nonneg.mpr (hs i hi).2
      · exact fun i hi => sub_le_self _ (hs i hi).1
    rw [sum_insert hx, prod_insert hx]
    nlinarith [ih hs]

/-- Finite forward entropy sum. The first law may vanish on some atoms. -/
def entropySum (s : Finset ι) (p r : ι → ℝ) :=
  ∑ i ∈ s, p i * log (p i / r i)

theorem psi_bounds (u : ℝ) (hu : 0 ≤ u) :
    0 ≤ u * log u - u + 1 ∧ u * log u - u + 1 ≤ (u-1)^2 := by
  rcases hu.eq_or_lt with h | h
  · subst u
    norm_num
  constructor
  · have h₁ := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.mpr h)) hu
    rw [log_inv, mul_sub, mul_inv_cancel₀ h.ne'] at h₁
    linarith
  · nlinarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos h) hu]

theorem log_mass_bound (p r : ℝ) (hp : 0 < p) (hr : 0 < r) :
    p * |log (p/r)| ≤ p * log (p/r) + 2 * max (r-p) 0 := by
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hr hp)) hp.le
  rw [log_div hr.ne' hp.ne', mul_sub, mul_sub, mul_div_cancel₀ _ hp.ne'] at h
  rw [log_div hp.ne' hr.ne']
  rcases le_total 0 (log p - log r) with ha | ha
  · rw [abs_of_nonneg ha]
    linarith [le_max_right (r-p) (0:ℝ)]
  · rw [abs_of_nonpos ha]
    linarith [le_max_left (r-p) (0:ℝ)]

theorem change_of_law (p r u : ℝ) (hp : 0 < p) (hr : 0 < r) (hu : 0 ≤ u) :
    p*u*log (p*u/r) - p*log (p/r) - (p*u-p) =
    p*(u*log u-u+1) + p*(u-1)*log (p/r) := by
  rcases hu.eq_or_lt with h | h
  · subst u
    ring
  rw [log_div (mul_pos hp h).ne' hr.ne', log_mul hp.ne' h.ne',
      log_div hp.ne' hr.ne']
  ring

/-- KL cost of a tilt depending on an arbitrary nonnegative integer statistic. -/
theorem tilt_identity (s : Finset ι) (p r : ι → ℝ) (j : ι → ℕ)
    (t Z : ℝ) (ht : 0 < t) (hZ : 0 < Z) (hs : ∑ i ∈ s, p i = 1)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hr : ∀ i ∈ s, 0 < r i) :
    entropySum s p (fun i => r i * t ^ j i / Z) =
    entropySum s p r - (∑ i ∈ s, p i * j i)*log t + log Z := by
  have hid : ∑ i ∈ s, p i * log Z = log Z := by rw [← sum_mul, hs, one_mul]
  unfold entropySum
  rw [← hid, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rcases (hp i hi).eq_or_lt with h | h
  · rw [← h]
    ring
  have ha := hr i hi
  rw [log_div h.ne' (by positivity), log_div (by positivity) hZ.ne',
    log_mul ha.ne' (by positivity), log_pow, log_div h.ne' ha.ne']
  ring

/-- Local form of the transfer estimate. The nonnegative envelope b can
be zero on typical reports and unrestricted on exceptional ones. -/
theorem entropy_atom (p r u δ b : ℝ) (hp : 0 < p) (hr : 0 < r)
    (hu : 0 ≤ u) (hd : 0 ≤ δ) (he : |u-1| ≤ δ+b) :
    |p*u*log (p*u/r) - p*log (p/r) - (p*u-p)| ≤
    p * (δ+b)^2 + δ * (p*log (p/r) + 2 * max (r-p) 0) +
    p*b*|log (p/r)| := by
  rw [change_of_law p r u hp hr hu]
  have hs : (u-1)^2 ≤ (δ+b)^2 := by
    rw [← sq_abs (u-1)]
    exact pow_le_pow_left₀ (abs_nonneg _) he _
  have h₁ := mul_le_mul_of_nonneg_left ((psi_bounds u hu).2.trans hs) hp.le
  have h₂ := mul_le_mul_of_nonneg_left (log_mass_bound p r hp hr) hd
  have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hp.le)
    (abs_nonneg (log (p/r)))
  apply (abs_add_le _ _).trans
  rw [abs_of_nonneg (mul_nonneg hp.le (psi_bounds u hu).1), abs_mul, abs_mul,
    abs_of_pos hp]
  linarith

theorem entropy_transfer (s : Finset ι) (p r u b : ι → ℝ) (δ : ℝ)
    (hp : ∀ i ∈ s, 0 < p i) (hr : ∀ i ∈ s, 0 < r i)
    (hu : ∀ i ∈ s, 0 ≤ u i) (hd : 0 ≤ δ)
    (he : ∀ i ∈ s, |u i - 1| ≤ δ + b i)
    (hm : ∑ i ∈ s, p i * u i = ∑ i ∈ s, p i) :
    |entropySum s (fun i => p i * u i) r - entropySum s p r| ≤
    (∑ i ∈ s, p i * (δ+b i)^2) +
    δ * (entropySum s p r + 2 * ∑ i ∈ s, max (r i - p i) 0) +
    ∑ i ∈ s, p i * b i * |log (p i / r i)| := by
  have h := sum_le_sum (s := s) (fun i hi =>
    entropy_atom _ _ _ _ _ (hp i hi) (hr i hi) (hu i hi) hd (he i hi))
  have h' := (abs_sum_le_sum_abs _ _).trans h
  simp only [sum_sub_distrib, hm, sub_self, sub_zero, sum_add_distrib,
             ← mul_sum] at h'
  exact h'

/-- Comparison along an unchanged edge of two adjacent sample sizes.
The quantities a,b are the endpoint probabilities of the same event. -/
theorem flow_step (a b μ d e c : ℝ) (hb : 0 ≤ b) (he : 0 ≤ e)
    (hd : 0 ≤ d) (hμ : 1/2 ≤ μ-d)
    (ha : (μ-d)*a ≤ c+e) (hc : c ≤ (μ+d)*b+e) :
    a ≤ (1+4*d)*b+4*e := by
  have h : (μ-d)*(a-b) ≤ 2*d*b+2*e := by linarith
  by_cases hab : a ≤ b
  · nlinarith [mul_nonneg hd hb]
  · nlinarith [mul_le_mul_of_nonneg_right hμ (sub_nonneg.mpr (le_of_not_ge hab))]

theorem flow_iteration (a : ℕ → ℝ) (t e : ℝ) (ht : 0 ≤ t)
    (h : ∀ i, a (i+1) ≤ t * a i + e) (k : ℕ) :
    a k ≤ t^k * a 0 + e * ∑ i ∈ range k, t^i := by
  induction k with
  | zero => simp
  | succ k ih =>
    apply (h k).trans
    apply (add_le_add_right (mul_le_mul_of_nonneg_left ih ht) e).trans
    rw [sum_range_succ', pow_succ]
    simp_rw [pow_succ', ← mul_sum]
    exact le_of_eq (by ring)

/-- A multiplicative event comparison excludes the upper tail of the
likelihood ratio, with the exceptional mass charged to the additive error. -/
theorem upper_exception (x y d e : ℝ) (hd : 0 < d)
    (he : x ≤ (1+d)*y + e) (ht : (1+2*d)*y ≤ x) :
    y ≤ e/d := by
  apply (le_div_iff₀ hd).2
  linarith

end BoundaryPairs
