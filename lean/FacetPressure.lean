import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite comparisons for exclusion costs and cumulative boundary estimates. -/
noncomputable section
namespace FacetPressure
open Finset Real

section Cubic

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable (T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)

/-- A cyclic cubic form is enough for the two-sided identity. -/
theorem symmetric_change (cyc : ∀ a b c, T a b c = T b c a) (x v : V) :
    T (x+v) (x+v) (x+v) + T (x-v) (x-v) (x-v) =
      2*T x x x + 6*T x v v := by
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  linarith [cyc x v v, cyc v v x]

theorem mixed_bound (cyc : ∀ a b c, T a b c = T b c a)
    (x y v : V) (s : ℝ) (hs : 0 ≤ s) (hsmall : s < 1)
    (hpos : 0 ≤ T x x y) (hv : (1-s) • v = s • x - y) :
    T x v v ≤ (T x y y + s^2 * T x x x)/(1-s)^2 := by
  have h : T x ((1-s) • v) ((1-s) • v) =
      T x (s • x - y) (s • x - y) := by rw [hv]
  simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
    smul_eq_mul] at h
  rw [cyc x y x, cyc y x x] at h
  have hden : 0 < 1-s := by linarith
  apply (le_div_iff₀ (by positivity : (0:ℝ) < (1-s)^2)).2
  linarith [mul_nonneg hs hpos]

/-- Lemma 2.1 given the two objective bounds, an entropy gap and
the displacement relation. B is the restricted lower bound. -/
theorem restriction (cyc : ∀ a b c, T a b c = T b c a)
    (x y v : V) (s τ H H₁ H₂ b B ε : ℝ)
    (hs : 0 ≤ s) (hsmall : s < 1) (ht : 0 ≤ τ)
    (hpos : 0 ≤ T x x y) (hv : (1-s) • v = s • x - y)
    (hx : T x x x + τ*H ≤ b+ε)
    (hq : B ≤ T (x+v) (x+v) (x+v) + τ*H₁)
    (hq' : b ≤ T (x-v) (x-v) (x-v) + τ*H₂)
    (hh : H₁+H₂-2*H ≤ 4*log 2*s) :
    B-b ≤ 2*ε+4*log 2*τ*s+6*(T x y y + s^2 * T x x x)/(1-s)^2 := by
  rw [mul_div_assoc]
  linarith [symmetric_change T cyc x v,
    mixed_bound T cyc x y v s hs hsmall hpos hv, mul_le_mul_of_nonneg_left hh ht]

end Cubic

theorem midpoint_translation (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    3 * |a-b|^3 ≤ 8*((a^3+b^3)/2 - ((a+b)/2)^3) := by
  have h : |a-b| ≤ a+b := by rw [abs_le]; constructor <;> linarith
  have hh := mul_le_mul_of_nonneg_right h (sq_nonneg |a-b|)
  rw [sq_abs] at hh
  rw [pow_succ, sq_abs]
  linarith

theorem entropy_half (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    (1+u)*log (1+u) + (1-u)*log (1-u) ≤ 2*log 2*u := by
  have h1 : (1:ℝ) ∈ Set.Ici (0:ℝ) := by norm_num
  have h2 : (2:ℝ) ∈ Set.Ici (0:ℝ) := by norm_num
  have h0 : (0:ℝ) ∈ Set.Ici (0:ℝ) := by norm_num
  have hsum : (1-u)+u=1 := by ring
  have ha := Real.convexOn_mul_log.2 h1 h2 (sub_nonneg.mpr hu') hu hsum
  have hb := Real.convexOn_mul_log.2 h1 h0 (sub_nonneg.mpr hu') hu hsum
  simp only [smul_eq_mul, mul_one, log_one, mul_zero, zero_mul, zero_add,
    add_zero] at ha hb
  rw [show 1-u+u*2=1+u by ring] at ha
  linarith

theorem entropy_atom (u : ℝ) (hu : |u| ≤ 1) :
    (1+u)*log (1+u) + (1-u)*log (1-u) ≤ 2*log 2*|u| := by
  have h := entropy_half |u| (abs_nonneg _) hu
  rcases le_total 0 u with hp|hn
  · rw [abs_of_nonneg hp] at h ⊢
    exact h
  · rw [abs_of_nonpos hn, sub_neg_eq_add, ← sub_eq_add_neg] at h
    rw [abs_of_nonpos hn, add_comm]
    exact h

variable {ι κ : Type*}

theorem entropy_gap (I : Finset ι) (p u : ι → ℝ) (s : ℝ)
    (hp : ∀ i ∈ I, 0 ≤ p i) (hu : ∀ i ∈ I, |u i| ≤ 1)
    (hs : ∑ i ∈ I, p i * |u i| = 2*s) :
    (∑ i ∈ I, p i * ((1+u i)*log (1+u i) + (1-u i)*log (1-u i))) ≤
    4*log 2*s := by
  calc
    _ ≤ ∑ i ∈ I, p i * (2*log 2*|u i|) := by
      exact sum_le_sum (fun i hi =>
        mul_le_mul_of_nonneg_left (entropy_atom _ (hu i hi)) (hp i hi))
    _ = 2*log 2 * ∑ i ∈ I, p i * |u i| := by
      rw [mul_sum]
      apply sum_congr rfl
      intros
      ring
    _ = _ := by rw [hs]; ring

/-- Remainder for an edge hit j times, after subtracting the tangent. -/
theorem hit_remainder (s r j : ℝ) (hs : s < 1) :
    0-1-(r*s-j)/(1-s) = (j-1-(r-1)*s)/(1-s) := by
  have hn : 1-s ≠ 0 := by linarith
  field_simp
  ring

/-- Reverse summation for a nonnegative array with bounded column loads. -/
theorem column_charges (I : Finset ι) (J : Finset κ) (x : κ → ℝ)
    (a : ι → κ → ℝ) (f : ι → ℝ) (B : ℝ)
    (hx : ∀ j ∈ J, 0 ≤ x j)
    (hrow : ∀ i ∈ I, f i ≤ ∑ j ∈ J, a i j * x j)
    (hcol : ∀ j ∈ J, ∑ i ∈ I, a i j ≤ B) :
    ∑ i ∈ I, f i ≤ B * ∑ j ∈ J, x j := by
  apply (sum_le_sum hrow).trans
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro j hj
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (hcol j hj) (hx j hj)

/-- A tangent-free substitute for concavity in the nested-band proof. -/
theorem power_cutoff (t x : ℝ) (ht : 0 ≤ t) (hx : 0 ≤ x) :
    t*x^5 ≤ t^6 + x^6 := by
  rcases le_total t x with h|h
  · have hh := mul_le_mul_of_nonneg_right h (pow_nonneg hx 5)
    linarith [pow_nonneg ht 6]
  · have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h 5) ht
    linarith [pow_nonneg hx 6]

/-- x is the sixth root of the cubic mass of a layer. Every tested
band has a lower bound on the weighted fifth powers. W controls
the row and column sums, so mass cannot be counted without limit. -/
theorem nested_charge (I : Finset ι) (J : Finset κ) (x : κ → ℝ)
    (a : ι → κ → ℝ) (W t c : ℝ)
    (hx : ∀ j ∈ J, 0 ≤ x j)
    (ha : ∀ i ∈ I, ∀ j ∈ J, 0 ≤ a i j)
    (hrow : ∀ i ∈ I, ∑ j ∈ J, a i j ≤ W)
    (hcol : ∀ j ∈ J, ∑ i ∈ I, a i j ≤ W)
    (hlo : ∀ i ∈ I, c ≤ ∑ j ∈ J, a i j * x j ^ 5)
    (ht : 0 ≤ t) (hsmall : 2*W*t^6 ≤ t*c) :
    I.card * (t*c/2) ≤ W * ∑ j ∈ J, x j ^ 6 := by
  have h : ∀ i ∈ I, t*c/2 ≤ ∑ j ∈ J, a i j * x j ^ 6 := by
    intro i hi
    have h₁ : t*c ≤ ∑ j ∈ J, (a i j * t^6 + a i j * x j ^ 6) := by
      apply (mul_le_mul_of_nonneg_left (hlo i hi) ht).trans
      rw [mul_sum]
      apply sum_le_sum
      intro j hj
      linarith [mul_le_mul_of_nonneg_left (power_cutoff t _ ht (hx j hj)) (ha i hi j hj)]
    rw [sum_add_distrib, ← sum_mul] at h₁
    linarith [mul_le_mul_of_nonneg_right (hrow i hi) (pow_nonneg ht 6)]
  have he := column_charges I J (fun j => x j ^ 6) a (fun _ => t*c/2) W
    (fun j hj => pow_nonneg (hx j hj) 6) h hcol
  simpa only [sum_const, nsmul_eq_mul] using he

/-- The geometric load when all possible distances are used once. -/
theorem geometric_load (q : ℝ) (hq : 0 ≤ q) (h1 : q < 1) (n : ℕ) :
    (∑ i ∈ range n, q^i) ≤ 1/(1-q) := by
  have h : (1-q) * ∑ i ∈ range n, q^i = 1-q^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, mul_add, ih, pow_succ]; ring
  rw [le_div_iff₀ (by linarith : 0 < 1-q), mul_comm, h]
  exact sub_le_self _ (pow_nonneg hq _)

/-- Absorb the error terms after cropping a thin band. -/
theorem mixed_forcing (A B C I h : ℝ)
    (cost : h ≤ A+B+C+I) (ha : 6*A ≤ h) (hb : 6*B ≤ h) (hc : 6*C ≤ h) :
    h/2 ≤ I := by
  linarith

/-- Inverse cubic size penalty, with the two resolution errors retained. -/
theorem cap_penalty (w loss mesh reg T c : ℝ)
    (hw : w ≤ loss + mesh + reg) (hT : 0 < T) (h : c ≤ T^3*w) :
    c/T^3 - (mesh+reg) ≤ loss := by
  have H := (div_le_iff₀ (by positivity : 0 < T^3)).2
    (show c ≤ w*T^3 by linarith)
  linarith

open Filter MeasureTheory

/-- A positive uniform cubic integral on every sufficiently thin band
on which the cube is integrable excludes local cubic integrability.
No assertion is made about the value of an integral off its domain. -/
theorem no_local_cube {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (E : ℕ → Set X) (f : X → ℝ) (c : ℝ)
    (hc : 0 < c) (hm : ∀ i, MeasurableSet (E i)) (hn : Antitone E)
    (hz : μ (⋂ i, E i) = 0)
    (hl : ∀ i, IntegrableOn (fun x => (f x)^3) (E i) μ →
      c ≤ ∫ x in E i, (f x)^3 ∂μ) :
    ∀ i, ¬ IntegrableOn (fun x => (f x)^3) (E i) μ := by
  intro i hi
  have ht := tendsto_setIntegral_of_antitone hm hn ⟨i, hi⟩
  have hz' : (∫ x in ⋂ i, E i, (f x)^3 ∂μ) = 0 := by
    rw [Measure.restrict_eq_zero.mpr hz]
    simp
  rw [hz'] at ht
  have h : c ≤ 0 := ge_of_tendsto ht ((eventually_ge_atTop i).mono
    (fun j hj => hl j (hi.mono_set (hn hj))))
  exact (not_le.mpr hc) h

end FacetPressure
