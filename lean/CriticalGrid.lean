import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite transfer and the real quadratic optimizations in Section 14. -/
namespace CriticalGrid
open Finset
noncomputable section

/-- A pointwise Cauchy inequality. The scalar a can have either sign. -/
theorem cap_point (a u z t : ℝ) (hu : 0 ≤ u) (huz : u ≤ z) (ht : 0 < t) :
    2*a*u ≤ a^2 * min z t + (u + u^2/t) := by
  rcases le_total z t with h|h
  · rw [min_eq_left h]
    linarith only [mul_nonneg hu (sq_nonneg (a-1)),
      mul_nonneg (sq_nonneg a) (sub_nonneg.mpr huz), div_nonneg (sq_nonneg u) ht.le]
  · rw [min_eq_right h]
    have he : 0 ≤ a^2*t - 2*a*u + u^2/t := by
      have hh := div_nonneg (sq_nonneg (a*t-u)) ht.le
      convert hh using 1
      field_simp
      ring
    linarith only [he, hu]

variable {Ω : Type*} [Fintype Ω]

theorem cap_sum (p u z : Ω → ℝ) (a t : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hu : ∀ i, 0 ≤ u i) (huz : ∀ i, u i ≤ z i) (ht : 0 < t) :
    2*a*(∑ i, p i * u i) ≤ a^2*(∑ i, p i * min (z i) t) +
      ((∑ i, p i * u i) + (∑ i, p i * (u i)^2)/t) := by
  simp only [div_eq_mul_inv, sum_mul, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hi := mul_le_mul_of_nonneg_left
    (cap_point a (u i) (z i) t (hu i) (huz i) ht) (hp i)
  rw [div_eq_mul_inv] at hi
  linarith only [hi]

/-- The capped second moment estimate needs no normalization of p. -/
theorem cap_bound (p u z : Ω → ℝ) (t : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hu : ∀ i, 0 ≤ u i) (huz : ∀ i, u i ≤ z i) (ht : 0 < t) :
    (∑ i, p i * u i)^2 ≤ (∑ i, p i * min (z i) t) *
      ((∑ i, p i * u i) + (∑ i, p i * (u i)^2)/t) := by
  let m := ∑ i, p i * u i
  let v := ∑ i, p i * (u i)^2
  let w := ∑ i, p i * min (z i) t
  have hm : 0 ≤ m := sum_nonneg fun i _ => mul_nonneg (hp i) (hu i)
  have hv : 0 ≤ v := sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  have hw : 0 ≤ w := sum_nonneg fun i _ =>
    mul_nonneg (hp i) (le_min ((hu i).trans (huz i)) ht.le)
  change m^2 ≤ w*(m+v/t)
  rcases hm.eq_or_lt with h0|h0
  · rw [← h0, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg hw (add_nonneg le_rfl (div_nonneg hv ht.le))
  let d := m+v/t
  have hd : 0 < d := add_pos_of_pos_of_nonneg h0 (div_nonneg hv ht.le)
  have h : 2*(d/m)*m ≤ (d/m)^2*w + d := cap_sum p u z (d/m) t hp hu huz ht
  field_simp at h
  rw [le_div_iff₀ (by positivity : 0 < m^2)] at h
  apply le_of_mul_le_mul_left _ hd
  change d*m^2 ≤ d*(w*d)
  linarith only [h]

def cost (A C l x : ℝ) : ℝ := x*A + x^2*C/2 + (1-x)*l

/-- Lower endpoint, upper endpoint, or stationary point. -/
def optimal (A C l r x : ℝ) : Prop :=
  r ≤ x ∧ x ≤ 1 ∧ ((x = r ∧ l ≤ A+x*C) ∨ (x = 1 ∧ A+x*C ≤ l) ∨ A+x*C = l)

theorem clipped (A C l r : ℝ) (hc : 0 < C) (hr : r ≤ 1) :
    optimal A C l r (max r (min 1 ((l-A)/C))) := by
  by_cases h : (l-A)/C ≤ r
  · rw [max_eq_left ((min_le_right _ _).trans h)]
    exact ⟨le_rfl, hr, Or.inl ⟨rfl, by linarith only [(div_le_iff₀ hc).mp h]⟩⟩
  by_cases g : 1 ≤ (l-A)/C
  · rw [min_eq_left g, max_eq_right hr]
    exact ⟨hr, le_rfl, Or.inr (Or.inl ⟨rfl, by linarith only [(le_div_iff₀ hc).mp g]⟩)⟩
  have h₁ := le_of_not_ge h
  have h₂ := le_of_not_ge g
  rw [min_eq_right h₂, max_eq_right h₁]
  exact ⟨h₁, h₂, Or.inr (Or.inr (by rw [div_mul_cancel₀ _ hc.ne']; ring))⟩

theorem minimal (A C l r x y : ℝ) (hc : 0 ≤ C) (h : optimal A C l r x)
    (hy : r ≤ y) (hy' : y ≤ 1) : cost A C l x ≤ cost A C l y := by
  have hd : 0 ≤ (y-x)*(A+x*C-l) := by
    rcases h.2.2 with ⟨e,h₁⟩|⟨e,h₁⟩|e
    · exact mul_nonneg (sub_nonneg.mpr (e.symm ▸ hy)) (sub_nonneg.mpr h₁)
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (by rw [e]; exact hy'))
        (sub_nonpos.mpr h₁)
    · rw [e, sub_self, mul_zero]
  unfold cost
  linarith only [hd, mul_nonneg hc (sq_nonneg (y-x))]

theorem moment_contact (A C r x : ℝ) (h : optimal A C 0 r x) :
    A+x*C-x^2*C/2-(1-r)*max (A+x*C) 0 = cost A C 0 x := by
  unfold cost
  rcases h.2.2 with ⟨e,h₁⟩|⟨e,h₁⟩|e
  · rw [max_eq_left h₁, e]; ring
  · rw [max_eq_right h₁, e]; ring
  · rw [max_eq_right e.le]; linarith only [congrArg (fun z => x*z) e, e]

theorem cap_contact (A C l x : ℝ) (h : optimal A C l 0 x) :
    A+x*C-x^2*C/2-max (A+x*C-l) 0 = cost A C l x := by
  unfold cost
  rcases h.2.2 with ⟨e,h₁⟩|⟨e,h₁⟩|e
  · rw [max_eq_left (sub_nonneg.mpr h₁), e]; ring
  · rw [max_eq_right (sub_nonpos.mpr h₁), e]; ring
  · rw [max_eq_right (sub_nonpos.mpr e.le)]; linarith only [congrArg (fun z => x*z) e, e]

/-- Mean and second moment bounds in a score band imply a lower bound
for the capped expectation, with the explicit factor 1/2. -/
theorem cap_exponential (p u z : Ω → ℝ) (L H l : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hu : ∀ i, 0 ≤ u i) (huz : ∀ i, u i ≤ z i)
    (hL : Real.exp L ≤ ∑ i, p i * u i)
    (hH : (∑ i, p i * (u i)^2) ≤ Real.exp H) :
    Real.exp (L - max (H-L-l) 0) ≤
      2 * ∑ i, p i * min (z i) (Real.exp l) := by
  let m := ∑ i, p i * u i
  let v := ∑ i, p i * (u i)^2
  let w := ∑ i, p i * min (z i) (Real.exp l)
  let d := max (H-L-l) 0
  have hm : 0 < m := lt_of_lt_of_le (Real.exp_pos L) hL
  have hw : 0 ≤ w := sum_nonneg fun i _ => mul_nonneg (hp i)
    (le_min ((hu i).trans (huz i)) (Real.exp_pos l).le)
  have ha : m ≤ m * Real.exp d := by
    exact le_mul_of_one_le_right hm.le (Real.one_le_exp_iff.mpr (le_max_right _ _))
  have hb : v / Real.exp l ≤ m * Real.exp d := by
    calc
      _ ≤ Real.exp H / Real.exp l := div_le_div_of_nonneg_right hH (Real.exp_pos l).le
      _ = Real.exp L * Real.exp (H-L-l) := by
        rw [← Real.exp_sub, ← Real.exp_add]
        congr 1
        ring
      _ ≤ _ := mul_le_mul hL (Real.exp_le_exp.mpr (le_max_left _ _))
        (Real.exp_pos _).le hm.le
  have hsq : m^2 ≤ w * (m+v/Real.exp l) := cap_bound p u z _ hp hu huz (Real.exp_pos l)
  change Real.exp (L-d) ≤ 2*w
  rw [Real.exp_sub, div_le_iff₀ (Real.exp_pos d)]
  refine hL.trans ?_
  apply le_of_mul_le_mul_left _ hm
  linarith only [hsq, mul_le_mul_of_nonneg_left (add_le_add ha hb) hw]

theorem critical_cap (p u z : Ω → ℝ) (A C l x e : ℝ)
    (h : optimal A C l 0 x) (hl : 0 ≤ l) (he : 0 ≤ e)
    (hp : ∀ i, 0 ≤ p i) (hu : ∀ i, 0 ≤ u i) (huz : ∀ i, u i ≤ z i)
    (hL : Real.exp (A+x*C-x^2*C/2-e) ≤ ∑ i, p i*u i)
    (hH : (∑ i, p i*(u i)^2) ≤ Real.exp (A+x*C+max (A+x*C) 0-x^2*C/2+e)) :
    Real.exp (cost A C l x - 3*e) ≤ 2 * ∑ i, p i * min (z i) (Real.exp l) := by
  refine le_trans (Real.exp_le_exp.mpr ?_) (cap_exponential p u z _ _ l hp hu huz hL hH)
  rw [← cap_contact A C l x h]
  have h₁ : A+x*C-l ≤ max (A+x*C-l) 0 := le_max_left _ _
  have h₂ : 0 ≤ max (A+x*C-l) 0 := le_max_right _ _
  rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
  refine max_le ?_ ?_
  · rcases le_total 0 (A+x*C) with ha|ha
    · rw [max_eq_left ha]; linarith only [h₁]
    · rw [max_eq_right ha]; linarith only [h₂, hl]
  · linarith only [h₂, he]

/-- The small-pair constant after correcting for sampling without replacement.
b can be either 0 or 1. The square completion is an algebraic identity. -/
theorem pair_shift (F B b χ x : ℝ) :
    2*F-2*b*B+χ*B-(2-x)^2*((χ-b)*B)/2 =
      2*(F-χ*B/2 + x*((χ-b)*B)) - x^2*((χ-b)*B)/2 := by ring

theorem single_shift (F B b χ x : ℝ) :
    F-b*B/2-(1-x)^2*((χ-b)*B)/2 =
      F-χ*B/2+x*((χ-b)*B)-x^2*((χ-b)*B)/2 := by ring

theorem test_midpoint (A C : ℝ) :
    optimal A C (A+C/2) 0 (1/2) ∧
      cost A C (A+C/2) (1/2) - (A+C/2) = -C/8 := by
  constructor
  · exact ⟨by norm_num, by norm_num, Or.inr (Or.inr (by ring))⟩
  · unfold cost; ring
end
end CriticalGrid
