import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite comparisons in Section 15. Coordinates below index the
observed sites. The masses of possible plants are conditional on the sample. -/
namespace PosteriorDeletion
open Finset
noncomputable section

variable {ι Ω : Type*} [Fintype ι] [Fintype Ω]

def mean (p : Ω → ℝ) (x : Ω → ι → ℝ) (i : ι) : ℝ := ∑ w, p w * x w i

def cov (p : Ω → ℝ) (x : Ω → ι → ℝ) (i j : ι) : ℝ :=
  (∑ w, p w * (x w i * x w j)) - mean p x i * mean p x j

/-- Constant plant size gives zero covariance against the all-ones vector. -/
theorem cov_zero (p : Ω → ℝ) (x : Ω → ι → ℝ) (k : ℝ)
    (hp : ∑ w, p w = 1) (hk : ∀ w, ∑ i, x w i = k) (j : ι) :
    ∑ i, cov p x i j = 0 := by
  have h : ∑ i, mean p x i = k := by
    unfold mean
    rw [sum_comm]
    simp only [← mul_sum, hk, ← sum_mul, hp, one_mul]
  unfold cov
  rw [sum_sub_distrib, ← sum_mul, h, sum_comm]
  unfold mean
  rw [mul_sum]
  apply sub_eq_zero.mpr
  refine sum_congr rfl fun w _ => ?_
  rw [← mul_sum, ← sum_mul, hk]
  ring

omit [Fintype ι] in
/-- Unnormalized mass after forbidding a site. This statement never divides
by the probability of the conditioning event. -/
theorem delete_mass (p : Ω → ℝ) (x : Ω → ι → ℝ) (i j : ι) :
    (∑ w, p w * (1-x w i) * x w j) =
      (1-mean p x i) * mean p x j - cov p x i j := by
  have h : (∑ w, p w * (1-x w i) * x w j) =
      mean p x j - ∑ w, p w * (x w i * x w j) := by
    unfold mean
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun w _ => by ring
  rw [h, cov]
  ring

omit [Fintype ι] in
theorem delete_mean (p : Ω → ℝ) (x : Ω → ι → ℝ) (i j : ι)
    (hi : mean p x i ≠ 1) :
    (∑ w, p w * (1-x w i) * x w j) / (1-mean p x i) =
      mean p x j - cov p x i j / (1-mean p x i) := by
  rw [delete_mass, sub_div, mul_div_cancel_left₀ _ (sub_ne_zero.mpr (Ne.symm hi))]

omit [Fintype ι] in
/-- A forced site has zero covariance. -/
theorem forced (p : Ω → ℝ) (x : Ω → ι → ℝ) (i j : ι)
    (hp : ∑ w, p w = 1) (hn : ∀ w, 0 ≤ p w) (hu : ∀ w, x w i ≤ 1)
    (hi : mean p x i = 1) : cov p x i j = 0 := by
  have hz : ∑ w, p w * (1-x w i) = 0 := by
    simp only [mul_sub, mul_one, sum_sub_distrib, hp]
    exact sub_eq_zero.mpr hi.symm
  have hw := (sum_eq_zero_iff_of_nonneg
    (fun w _ => mul_nonneg (hn w) (sub_nonneg.mpr (hu w)))).mp hz
  have h := delete_mass p x i j
  simp only [hw _ (mem_univ _), zero_mul, sum_const_zero, hi, sub_self] at h
  linarith only [h]

def normSq (a : ι → ℝ) : ℝ := ∑ j, a j ^ 2

/-- Weighted conditional identity before taking the sample expectation
and dividing by k squared. No positivity assumption on the test. -/
theorem weighted_deletion (a f : ι → ℝ) (M : ι → ι → ℝ)
    (h : ∀ i, a i = 1 → ∀ j, M i j = 0) :
    (∑ i, f i * (1-a i) *
      (normSq (fun j => a j - M i j / (1-a i)) - normSq a)) =
    (∑ i, f i * (normSq (M i) / (1-a i))) -
      2 * ∑ i, f i * (∑ j, a j * M i j) := by
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases ha : a i = 1
  · simp [ha, h i ha]
  have hn : 1 - a i ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
  simp only [normSq, ← sum_sub_distrib, div_eq_mul_inv, sum_mul, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  field_simp
  ring

theorem deletion (a : ι → ℝ) (M : ι → ι → ℝ)
    (h : ∀ i, a i = 1 → ∀ j, M i j = 0) (hc : ∀ j, ∑ i, M i j = 0) :
    (∑ i, (1-a i) *
      (normSq (fun j => a j - M i j / (1-a i)) - normSq a)) =
      ∑ i, normSq (M i) / (1-a i) := by
  have hw := weighted_deletion a (fun _ => 1) M h
  have hz : (∑ i, ∑ j, a j * M i j) = 0 := by
    rw [sum_comm]
    simp only [← mul_sum, hc, mul_zero, sum_const_zero]
  simpa only [one_mul, hz, mul_zero, sub_zero] using hw

/-- The actual posterior calculation from finite masses, including a possible
zero probability of deleting any specified site. -/
theorem posterior_step (p : Ω → ℝ) (x : Ω → ι → ℝ) (k : ℝ)
    (hp : ∑ w, p w = 1) (hn : ∀ w, 0 ≤ p w) (hu : ∀ w i, x w i ≤ 1)
    (hk : ∀ w, ∑ i, x w i = k) :
    (∑ i, (1-mean p x i) *
      (normSq (fun j => (∑ w, p w * (1-x w i) * x w j) / (1-mean p x i)) -
       normSq (mean p x))) =
    ∑ i, normSq (cov p x i) / (1-mean p x i) := by
  refine Eq.trans ?_ (deletion _ _ (fun i hi j => forced p x i j hp hn
    (fun w => hu w i) hi) (cov_zero p x k hp hk))
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : mean p x i = 1
  · simp [hi]
  · simp only [delete_mean p x i _ hi]

/-- A scalar form of the norm quotient. u is the norm of a normalized
covariance column. The value at a=0 and a=1 is defined to be zero. -/
def phi (a u : ℝ) := u^2 / (a*(1-a))
def dual (a u z : ℝ) := 2*z*u - a*(1-a)*z^2

theorem dual_max (a u z : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hu : 0 ≤ u) (hb : u ≤ 2*(a*(1-a))) : dual a u z ≤ phi a u := by
  unfold dual phi
  rcases (mul_nonneg ha (sub_nonneg.mpr ha')).eq_or_lt with hz|hz
  · have he : u = 0 := by linarith only [hb,hu,hz]
    simp [he, ← hz]
  · rw [le_div_iff₀ hz]
    linarith only [sq_nonneg (u - z*(a*(1-a)))]

theorem dual_attained (a u : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hu : 0 ≤ u) (hb : u ≤ 2*(a*(1-a))) :
    ∃ z : ℝ, 0 ≤ z ∧ z ≤ 2 ∧ dual a u z = phi a u := by
  rcases (mul_nonneg ha (sub_nonneg.mpr ha')).eq_or_lt with hz|hz
  · exact ⟨0,le_rfl,by positivity,by simp [dual,phi,← hz]⟩
  · refine ⟨u/(a*(1-a)),div_nonneg hu hz.le,(div_le_iff₀ hz).mpr hb,?_⟩
    have hap : 0 < a := lt_of_le_of_ne ha (by intro he; rw [← he] at hz; simp at hz)
    have hh : 0 < 1-a := pos_of_mul_pos_right hz ha
    unfold dual phi
    field_simp
    ring

theorem phi_diff (a b u v : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hs : u ≤ 2*(a*(1-a))) (ht : v ≤ 2*(b*(1-b))) :
    phi a u - phi b v ≤ 4*(|a-b|+|u-v|) := by
  obtain ⟨z,hz,hh,he⟩ := dual_attained a u ha ha' hu hs
  have h₁ : 2*z*(u-v) ≤ 4*|u-v| := by
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity : 0 ≤ 2*z)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hh]) (abs_nonneg _))
  have h₂ : b*(1-b)-a*(1-a) ≤ |a-b| := by
    calc
      _ = (a-b)*(a+b-1) := by ring
      _ ≤ |(a-b)*(a+b-1)| := le_abs_self _
      _ ≤ _ := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _)
          (abs_le.mpr ⟨by linarith, by linarith⟩)
  have h₃ := (mul_le_mul_of_nonneg_right h₂ (sq_nonneg z)).trans
    (mul_le_mul_of_nonneg_left (show z^2 ≤ 4 by nlinarith) (abs_nonneg (a-b)))
  rw [← he]
  have hd := dual_max b v z hb hb' hv ht
  unfold dual at hd ⊢
  linarith only [hd, h₁, h₃]

theorem phi_lipschitz (a b u v : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hs : u ≤ 2*(a*(1-a))) (ht : v ≤ 2*(b*(1-b))) :
    |phi a u - phi b v| ≤ 4*(|a-b|+|u-v|) := by
  apply abs_sub_le_iff.mpr
  refine ⟨phi_diff a b u v ha ha' hb hb' hu hv hs ht, ?_⟩
  rw [abs_sub_comm a b, abs_sub_comm u v]
  exact phi_diff b a v u hb hb' ha ha' hv hu ht hs

/-- Completing a square handles the trace and the cross term in one bound. -/
theorem cross_bound (a b M : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hf : a = 1 → M = 0) :
    2*((M+a*b)^2 - a^2*b^2) ≤ a*(1-a)*b^2 + 6*(M^2/(1-a)) := by
  rcases ha'.eq_or_lt with h|h
  · simp [hf h,h]
  have hn := sub_pos.mpr h
  have hs : 4*M*a*b ≤ a^2*b^2*(1-a) + 4*(M^2/(1-a)) := by
    have hh := div_nonneg (sq_nonneg (a*b*(1-a)-2*M)) hn.le
    have he : 0 ≤ a^2*b^2*(1-a) - 4*M*a*b + 4*(M^2/(1-a)) := by
      convert hh using 1
      field_simp
      ring
    linarith only [he]
  have he : M^2 ≤ M^2/(1-a) := by
    rw [le_div_iff₀ hn]
    linarith only [mul_nonneg ha (sq_nonneg M)]
  linarith only [hs,he,mul_nonneg ha (mul_nonneg (sq_nonneg (1-a)) (sq_nonneg b))]

/-- The squared inner product of two independent draws, expanded into
coordinate moments. -/
theorem pair_square (p : Ω → ℝ) (x : Ω → ι → ℝ) :
    (∑ w, ∑ y, p w*p y*(∑ i, x w i*x y i)^2) =
      ∑ i, ∑ j, (cov p x i j + mean p x i*mean p x j)^2 := by
  simp only [cov, sub_add_cancel, pow_two, sum_mul, mul_sum]
  simp_rw [sum_comm (γ := Ω) (α := ι)]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun w _ => sum_congr rfl fun y _ => by ring

/-- Equation (15.3) multiplied by k squared, starting from posterior
masses. Neither the grid nor a uniform prior is required. -/
theorem posterior_variance (p : Ω → ℝ) (x : Ω → ι → ℝ) (k : ℝ)
    (hp : ∑ w, p w = 1) (hn : ∀ w, 0 ≤ p w)
    (hl : ∀ w i, 0 ≤ x w i) (hu : ∀ w i, x w i ≤ 1)
    (hk : ∀ w, ∑ i, x w i = k) :
    normSq (mean p x) * (k - normSq (mean p x)) ≤
      2*(k*normSq (mean p x) - ∑ w, ∑ y, p w*p y*(∑ i, x w i*x y i)^2) +
      6*(∑ i, normSq (cov p x i)/(1-mean p x i)) := by
  have h0 (i : ι) : 0 ≤ mean p x i := sum_nonneg fun w _ => mul_nonneg (hn w) (hl w i)
  have h1 (i : ι) : mean p x i ≤ 1 := by
    exact le_trans (sum_le_sum fun w _ => mul_le_of_le_one_right (hn w) (hu w i)) hp.le
  have hsum : ∑ i, mean p x i = k := by
    unfold mean
    rw [sum_comm]
    simp only [← mul_sum, hk, ← sum_mul, hp, one_mul]
  have hrow : ∑ i, mean p x i * (1-mean p x i) = k - normSq (mean p x) := by
    simp only [mul_sub, mul_one, sum_sub_distrib, hsum, normSq, pow_two]
  let a := mean p x
  let M := cov p x
  have hh : 2*((∑ i, ∑ j, (M i j + a i*a j)^2) - normSq a * normSq a) ≤
      (k - normSq a)*normSq a + 6*(∑ i, normSq (M i)/(1-a i)) := by
    have hrow' : ∑ i, a i * (1-a i) = k - normSq a := hrow
    rw [← hrow', sum_mul]
    simp only [normSq, mul_sum, div_eq_mul_inv, sum_mul, ← sum_sub_distrib,
      ← sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    have hc := cross_bound (a i) (a j) (M i j) (h0 i) (h1 i)
      (fun hi => forced p x i j hp hn (fun w => hu w i) hi)
    rw [div_eq_mul_inv] at hc
    linarith only [hc]
  rw [pair_square]
  dsimp only [M,a] at hh
  linarith only [hh]

/-- The fraction of disagreements between the bits of Y on X and
their average. Scale by k to avoid any division. -/
theorem bit_deviation (r k : ℝ) (y : ι → ℝ)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hy : ∀ i, y i = 0 ∨ y i = 1)
    (hs : (∑ i, y i) = k*r) (hk : (Fintype.card ι : ℝ) = k) :
    ∑ i, |y i-r| = 2*k*r*(1-r) := by
  calc
    _ = ∑ i, (r + y i*(1-2*r)) := by
      refine sum_congr rfl fun i _ => ?_
      rcases hy i with h|h
      · simp [h,abs_of_nonneg hr]
      · rw [h,abs_of_nonneg (sub_nonneg.mpr hr')]; ring
    _ = _ := by
      rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, hk, ← sum_mul, hs]
      ring

/-- Converting conditional mean overlap into a binary decision. -/
theorem binary_error (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    |q - (if 1/2 < q then 1 else 0)| ≤ 2*(q*(1-q)) := by
  split
  next h =>
    rw [abs_of_nonpos (sub_nonpos.mpr h1)]
    linarith only [mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr h1)]
  next h =>
    rw [sub_zero, abs_of_nonneg h0]
    linarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_gt h)) h0]
end
end PosteriorDeletion
