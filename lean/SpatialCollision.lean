import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Translation costs and the measure-theoretic tail argument of Section 19. -/
namespace SpatialCollision
open Real MeasureTheory
noncomputable section

theorem cubic_gap (r s : ℝ) :
    (r^3+s^3)/2-((r+s)/2)^3 = 3/8*(r+s)*(r-s)^2 := by ring

theorem tangent (r s : ℝ) :
    s^3-r^3-3*r^2*(s-r) = (s-r)^2*(s+2*r) := by ring

theorem entropy_cost (x m : ℝ) (hx : 0 ≤ x) (hm : 0 < m) :
    (sqrt x - sqrt m)^2 ≤ x*log (x/m)-x+m := by
  rcases hx.eq_or_lt with h|h
  · subst x
    simp [sq_sqrt hm.le]
  have a := log_le_sub_one_of_pos (div_pos (sqrt_pos.2 hm) (sqrt_pos.2 h))
  rw [log_div (sqrt_pos.2 hm).ne' (sqrt_pos.2 h).ne', log_sqrt hm.le, log_sqrt h.le] at a
  have b := mul_le_mul_of_nonneg_left a h.le
  rw [mul_sub, mul_sub, mul_one, ← mul_div_assoc x (sqrt m)] at b
  have c : x * sqrt m / sqrt x = sqrt x * sqrt m := by
    rw [div_eq_iff (sqrt_pos.2 h).ne']
    nlinarith [congrArg (· * sqrt m) (sq_sqrt h.le)]
  rw [c] at b
  rw [log_div h.ne' hm.ne']
  nlinarith [sq_sqrt h.le, sq_sqrt hm.le]

theorem midpoint_cost (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (sqrt x - sqrt y)^2/4 ≤
      (x*log x + y*log y)/2 - (x+y)/2 * log ((x+y)/2) := by
  let m := (x+y)/2
  by_cases h : 0 < m
  · have aux (v : ℝ) (hv : 0 ≤ v) :
        (sqrt v - sqrt m)^2 ≤ v*log v - v*log m - v + m := by
      have q := entropy_cost v m hv h
      rcases hv.eq_or_lt with he|he
      · simpa [← he] using q
      rw [log_div he.ne' h.ne',mul_sub] at q
      exact q
    change _ ≤ _ - m * log m
    nlinarith [aux x hx,aux y hy,sq_nonneg (sqrt x+sqrt y-2*sqrt m),
      show 2*m = x+y by unfold m; ring,
      show 2*m*log m = (x+y)*log m by unfold m; ring]
  · unfold m at h
    have u : x = 0 := by linarith
    have v : y = 0 := by linarith
    simp [u,v]

theorem denominator (d e : ℝ) (hd : d ≠ 0) (hu : 2*d+e ≠ 0) :
    1/(2*(2*d+e)) = 1/(4*d) - e/(8*d^2) + e^2/(8*d^2*(2*d+e)) := by
  field_simp
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Tail mass of the original density, with the same base measure throughout. -/
def tail (μ : Measure Ω) (f : Ω → ℝ) (t : ℝ) :=
  ∫ x, {x | t < f x}.indicator f x ∂μ

theorem split_cost (u v t : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : 0 < t)
    (hlt : t < u) :
    u ≤ 4*(sqrt u - sqrt v)^2 + (16/t^2)*(v^2*u) := by
  have p : 0 ≤ (16/t^2)*(v^2*u) := by positivity
  by_cases h : v ≤ t/4
  · have b : 2*sqrt v ≤ sqrt u := by
      nlinarith [sqrt_nonneg u,sqrt_nonneg v,sq_sqrt hu,sq_sqrt hv]
    nlinarith [sq_sqrt hu,mul_nonneg (sqrt_nonneg u) (sub_nonneg.mpr b),
      sq_nonneg (sqrt u-2*sqrt v)]
  · have b : 1 ≤ 16/t^2*v^2 := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < t^2)]
      nlinarith
    rw [← mul_assoc (16/t^2)]
    nlinarith [mul_le_mul_of_nonneg_right b hu,sq_nonneg (sqrt u-sqrt v)]

theorem mass_bound (f g : Ω → ℝ) (t : ℝ) (ht : 0 < t)
    (hf : Measurable f) (hi : Integrable f μ)
    (hn : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (ha : Integrable (fun x => (sqrt (f x) - sqrt (g x))^2) μ)
    (hb : Integrable (fun x => (g x)^2*f x) μ) :
    tail μ f t ≤ 4*(∫ x, (sqrt (f x) - sqrt (g x))^2 ∂μ)
      + (16/t^2)*(∫ x, (g x)^2*f x ∂μ) := by
  unfold tail
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (ha.const_mul 4) (hb.const_mul (16/t^2))]
  apply integral_mono (hi.indicator (measurableSet_lt measurable_const hf))
    ((ha.const_mul 4).add (hb.const_mul (16/t^2)))
  intro x
  by_cases h : t < f x
  · rw [Set.indicator_of_mem (show x ∈ {x | t < f x} from h)]
    exact split_cost _ _ _ (hn x) (hg x) ht h
  · rw [Set.indicator_of_not_mem (show x ∉ {x | t < f x} from h)]
    exact add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (hn x)))

/-- The estimates need only be supplied at the balancing scale. -/
theorem balance (f g : Ω → ℝ) (D A B t : ℝ) (ht : 0 < t) (hd : 0 < D)
    (hf : Measurable f) (hi : Integrable f μ)
    (hn : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (ha : Integrable (fun x => (sqrt (f x) - sqrt (g x))^2) μ)
    (hb : Integrable (fun x => (g x)^2*f x) μ)
    (hs : (∫ x, (sqrt (f x) - sqrt (g x))^2 ∂μ) ≤ A*D*(1/(t*sqrt D)))
    (hw : (∫ x, (g x)^2*f x ∂μ) ≤ B/(1/(t*sqrt D))) :
    tail μ f t ≤ (4*A+16*B)*sqrt D/t := by
  refine (mass_bound f g t ht hf hi hn hg ha hb).trans ?_
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 4))
    (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 16/t^2)))
  apply le_of_eq
  have he := sqrt_pos.2 hd
  field_simp
  ring_nf
  rw [sq_sqrt hd.le]
  ring

/-- A dyadic layer integral, avoiding any assumption of finite base volume. -/
theorem dyadic_step (f : Ω → ℝ) (hf : Measurable f) (hi : Integrable f μ)
    (hn : ∀ x, 0 ≤ f x) (C : ℝ)
    (hC : ∀ t : ℝ, 0 < t → tail μ f t ≤ C/t) (j : ℕ) :
    (∫ x, min (f x) (2^j) * f x ∂μ) ≤ (∫ x, f x ∂μ) + j*C := by
  have cut (i : ℕ) : Integrable (fun x => min (f x) (2^i) * f x) μ := by
    apply Integrable.mono' (hi.const_mul ((2:ℝ)^i))
      (((hf.min measurable_const).mul hf).aestronglyMeasurable)
    filter_upwards with x
    rw [Real.norm_of_nonneg (mul_nonneg (le_min (hn x) (by positivity)) (hn x))]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (hn x)
  induction j with
  | zero =>
    rw [Nat.cast_zero,zero_mul,add_zero]
    apply integral_mono (cut 0) hi
    intro x
    change min (f x) ((2:ℝ)^(0:ℕ)) * f x ≤ f x
    rw [pow_zero]
    exact mul_le_of_le_one_left (hn x) (min_le_right _ _)
  | succ j ih =>
    let t := (2:ℝ)^j
    have ht : 0 < t := by unfold t; positivity
    let s := {x | t < f x}
    have hs : MeasurableSet s := measurableSet_lt measurable_const hf
    have u := (hi.indicator hs).const_mul t
    calc
      _ ≤ ∫ x, min (f x) (2^j) * f x + t * s.indicator f x ∂μ := by
        apply integral_mono (cut (j+1)) ((cut j).add u)
        intro x
        rw [pow_succ]
        change min (f x) (t*2) * f x ≤ min (f x) t * f x + t * s.indicator f x
        by_cases h : t < f x
        · rw [Set.indicator_of_mem (show x ∈ s from h),min_eq_right h.le]
          linarith only [mul_le_mul_of_nonneg_right (min_le_right (f x) (t*2)) (hn x)]
        · rw [Set.indicator_of_not_mem (show x ∉ s from h),min_eq_left (le_of_not_gt h),
            mul_zero,add_zero]
          exact mul_le_mul_of_nonneg_right (min_le_left _ _) (hn x)
      _ = (∫ x, min (f x) (2^j)*f x ∂μ) + t * tail μ f t := by
        rw [integral_add (cut j) u, integral_const_mul]
        rfl
      _ ≤ _ := by
        have b := (le_div_iff₀ ht).mp (hC t ht)
        rw [Nat.cast_succ]
        linarith

theorem second_moment (f : Ω → ℝ) (hf : Measurable f) (hi : Integrable f μ)
    (hn : ∀ x, 0 ≤ f x) (h1 : (∫ x, f x ∂μ) = 1) (C : ℝ)
    (hC : ∀ t : ℝ, 0 < t → tail μ f t ≤ C/t)
    (j : ℕ) (hj : ∀ x, f x ≤ 2^j) :
    (∫ x, (f x)^2 ∂μ) ≤ 1 + j*C := by
  have h := dyadic_step f hf hi hn C hC j
  simpa only [min_eq_left (hj _),h1,sq] using h

/-- Combined result for a normalized density with a chosen smoothing at
each positive threshold. The projection and entropy bounds are inputs. -/
theorem collision_bound (f : Ω → ℝ) (g : ℝ → Ω → ℝ) (D A B : ℝ)
    (hd : 0 < D) (hf : Measurable f) (hi : Integrable f μ)
    (hn : ∀ x, 0 ≤ f x) (h1 : (∫ x, f x ∂μ) = 1)
    (hg : ∀ t > 0, ∀ x, 0 ≤ g t x)
    (ha : ∀ t > 0, Integrable (fun x => (sqrt (f x) - sqrt (g t x))^2) μ)
    (hb : ∀ t > 0, Integrable (fun x => (g t x)^2*f x) μ)
    (hs : ∀ t > 0, (∫ x, (sqrt (f x) - sqrt (g t x))^2 ∂μ) ≤ A*D*(1/(t*sqrt D)))
    (hw : ∀ t > 0, (∫ x, (g t x)^2*f x ∂μ) ≤ B/(1/(t*sqrt D)))
    (j : ℕ) (hj : ∀ x, f x ≤ 2^j) :
    (∫ x, (f x)^2 ∂μ) ≤ 1 + j*((4*A+16*B)*sqrt D) := by
  apply second_moment f hf hi hn h1 _ _ j hj
  intro t ht
  exact balance f (g t) D A B t ht hd hf hi hn (hg t ht) (ha t ht)
    (hb t ht) (hs t ht) (hw t ht)

end
end SpatialCollision
