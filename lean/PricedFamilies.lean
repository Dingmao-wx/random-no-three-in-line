import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite steps in Grid Section 23. -/
namespace PricedFamilies
open Finset
noncomputable section

variable {ι : Type*} [Fintype ι]

def residual (x w : ℝ) := (x-w)^2*(x+2*w)

theorem tangent (x w : ℝ) : x^3 = 3*x*w^2 - 2*w^3 + residual x w := by
  unfold residual
  ring

/-- The surviving measure is dominated bin by bin by the full histogram. -/
theorem lost_bins (full kept picked : ι → ℝ) (cap : ∀ i, picked i ≤ full i)
    (sub : ∀ i, kept i ≤ full i) :
    (∑ i, picked i) - (∑ i, min (picked i) (kept i)) ≤
      (∑ i, full i) - ∑ i, kept i := by
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  rcases le_total (picked i) (kept i) with h|h
  · rw [min_eq_left h, sub_self]
    exact sub_nonneg.mpr (sub i)
  · rw [min_eq_right h]
    linarith only [cap i]

theorem bin_value (picked kept f g : ι → ℝ) (width : ℝ)
    (unit : ∑ i, picked i ≤ 1) (hw : 0 ≤ width)
    (hp : ∀ i, 0 ≤ picked i) (hk : ∀ i, 0 ≤ kept i)
    (hf : ∀ i, 0 ≤ f i) (bins : ∀ i, g i ≤ f i + width) :
    ∑ i, min (picked i) (kept i) * g i ≤ (∑ i, picked i * f i) + width := by
  calc
    _ ≤ ∑ i, picked i * (f i + width) := by
      refine sum_le_sum fun i _ => ?_
      exact (mul_le_mul_of_nonneg_left (bins i) (le_min (hp i) (hk i))).trans
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (add_nonneg (hf i) hw))
    _ ≤ _ := by
      simp_rw [mul_add, sum_add_distrib, ← sum_mul]
      linarith only [mul_le_mul_of_nonneg_right unit hw]

theorem price_cancel (k j H J a D r E e : ℝ) :
    (k-j)*(H+3*a*D*J) + k*a*D*(-2*J+E+3*e) + r*j =
      k*(H+a*D*J) + (r-(H+3*a*D*J))*j + k*a*D*(E+3*e) := by ring

theorem common_small (v z w : ℝ) :
    3*v*w^2-v^3 = 2*v*w^2 - v*((v+z)^2-w^2) + v*z*((v+z)+v) := by ring

theorem common_large (v z w : ℝ) :
    3*v*w^2-v^3 = 2*w^3 - residual (v+z) w - 2*z*w^2 +
      z*((v+z)^2-w^2) + z*v*((v+z)+v) := by
  unfold residual
  ring

theorem mix_gain {v z : ℝ} (hz : 0 ≤ z) :
    (v+z)*v*z ≤ z*v*((v+z)+v) := by
  linarith only [mul_nonneg hz (sq_nonneg v)]

theorem small_bound {v z : ℝ} (hv : 0 ≤ v) (hz : 0 ≤ z) (w : ℝ) :
    2*v*w^2+(v+z)*v*z-v*|(v+z)^2-w^2| ≤ 3*v*w^2-v^3 := by
  rw [common_small v z w]
  linarith only [mix_gain (v:=v) hz,
    mul_le_mul_of_nonneg_left (le_abs_self ((v+z)^2-w^2)) hv]

theorem large_bound {v z : ℝ} (hz : 0 ≤ z) (w : ℝ) :
    2*w^3-2*z*w^2+(v+z)*v*z-residual (v+z) w-z*|(v+z)^2-w^2| ≤ 3*v*w^2-v^3 := by
  rw [common_large v z w]
  linarith only [mix_gain (v:=v) hz,
    mul_le_mul_of_nonneg_left (neg_le_abs ((v+z)^2-w^2)) hz]

theorem error_charge {b x w : ℝ} (hb : b ≤ x) (hw : 0 ≤ w) :
    b*(x-w)^2 ≤ residual x w := by
  unfold residual
  rw [mul_comm b]
  exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)

/-- Young's inequality with an adjustable scale in place of Cauchy-Schwarz. -/
theorem shift_point {b x w r : ℝ} (hb : 0 ≤ b) (hw : 0 ≤ w) (hr : 0 < r) :
    r*b*|x^2-w^2| ≤ r^2*(b*w^2) + (1+r)*(b*(x-w)^2) := by
  have h : |x^2-w^2| ≤ (x-w)^2 + 2*w*|x-w| := by
    calc
      _ = |(x-w)^2 + 2*w*(x-w)| := by ring_nf
      _ ≤ |(x-w)^2| + |2*w*(x-w)| := abs_add_le _ _
      _ = _ := by rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*w)]
  have h2 := sq_nonneg (r*w-|x-w|)
  have ha : r*|x^2-w^2| ≤ r^2*w^2 + (1+r)*(x-w)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left h hr.le, h2, sq_abs (x-w)]
  linarith only [mul_le_mul_of_nonneg_left ha hb]

theorem shift (b x w : ι → ℝ) {r : ℝ} (hr : 0 < r)
    (hb : ∀ i, 0 ≤ b i) (hw : ∀ i, 0 ≤ w i) (hbx : ∀ i, b i ≤ x i) :
    r*(∑ i, b i*|(x i)^2-(w i)^2|) ≤
    r^2*(∑ i, b i*(w i)^2) + (1+r)*(∑ i, residual (x i) (w i)) := by
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  exact (shift_point (hb i) (hw i) hr).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (error_charge (hbx i) (hw i)) (by positivity)))
/-- A sufficient scaled form of the error used in (23.9) when s ≤ C u.
Use r = 1/T. The hypotheses bound the small colour and the single energy. -/
theorem shift_scale {T d A B C h u err : ℝ} (ht : 1 ≤ T) (hd : 0 < d)
    (hs : d ≤ T^2) (hu : 0 ≤ u) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (size : C ≤ A*u) (cost : h ≤ B*u/d)
    (prev : (1/T)*err ≤ (1/T)^2*C + (1+1/T)*h) :
    d*err ≤ (A+2*B)*T*u := by
  have ht0 : 0 < T := by linarith
  have hx : err ≤ C/T + (T+1)*h := by
    calc
      err = T * (1/T * err) := by field_simp
      _ ≤ T * ((1/T)^2*C + (1+1/T)*h) := mul_le_mul_of_nonneg_left prev ht0.le
      _ = _ := by field_simp; ring
  have hc : d*(C/T) ≤ A*T*u := by
    rw [← mul_div_assoc, div_le_iff₀ ht0]
    linarith only [mul_le_mul_of_nonneg_left size hd.le, mul_le_mul_of_nonneg_right hs (mul_nonneg ha hu)]
  have hh := (le_div_iff₀ hd).mp cost
  linarith only [mul_le_mul_of_nonneg_left hx hd.le, hc,
    mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ T+1),
    mul_le_mul_of_nonneg_right ht (mul_nonneg hb hu)]

theorem paid_split {s u T M a C : ℝ} (h : 0 < a)
    (small : s ≤ T*u ∨ (4+C)*s ≤ a*M) (hC : 0 ≤ C) (hm : 0 ≤ M) :
    4*s + C*s ≤ a*M + (4+C)*max (T*u) 0 := by
  rcases small with h1|h1
  · linarith only [mul_nonneg h.le hm, mul_le_mul_of_nonneg_left
      (h1.trans (le_max_left (T*u) 0)) (by positivity : 0 ≤ 4+C)]
  · linarith only [h1, mul_nonneg (by positivity : 0 ≤ 4+C) (le_max_right (T*u) 0)]

theorem rare {C c T u : ℝ} (ht : 0 < T) (hu : 0 ≤ u)
    (hc : c/T ≤ 1/4) (hC : C*c ≤ 1/8) :
    (1-c/T)*(-u/2) + c/T*(C*T*u) ≤ -u/4 := by
  have eq : c/T*(C*T*u) = C*c*u := by field_simp; ring
  rw [eq]
  linarith only [mul_le_mul_of_nonneg_right hc hu, mul_le_mul_of_nonneg_right hC hu]

theorem old_window {T d c A : ℝ} (ht : 0 < T) (hd : 0 < d)
    (h : A*T ≤ c*d) : A/d ≤ c/T := (div_le_div_iff₀ hd ht).mpr h

end
end PricedFamilies
