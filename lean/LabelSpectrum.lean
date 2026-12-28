import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite estimates for Grid Section 26. The quantities s,d denote σ,δ. -/
namespace LabelSpectrum
open Finset
noncomputable section
variable {ι : Type*} [Fintype ι]

theorem jump {m n r t : ℝ} (hm : 0 ≤ m) (hu : m ≤ 4/3) (hn : 1/2 ≤ n)
    (ht : 0 ≤ t) (hv : t ≤ 1) :
    (n*t-m*r)^2 ≤ 8*n*(t-r)^2+2*(n-m)^2 := by
  have a : m^2 ≤ 4*n := by nlinarith
  have b : t^2 ≤ 1 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right a (sq_nonneg (t-r)),
    mul_le_mul_of_nonneg_right b (sq_nonneg (n-m)), sq_nonneg (m*(t-r)-t*(n-m))]

theorem stopped {m : ℝ} (hm : 4/3 ≤ m) :
    m^2 ≤ 16*(m-1)^2 := by
  nlinarith [mul_nonneg (show 0 ≤ 3*m-4 by linarith) (show 0 ≤ 5*m-4 by linarith)]

/-- The conditional expectation on the leaves of a stopped branch. -/
theorem stopped_branch (w m b : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (unit : ∑ i, w i = 1)
    (hb : ∀ i, 0 ≤ b i) (cap : ∀ i, b i ≤ m i) (stop : 4/3 ≤ ∑ i, w i*m i) :
    ∑ i, w i*(b i)^2 ≤ 16*∑ i, w i*(m i-1)^2 := by
  let z := ∑ i, w i*m i
  have sq : 0 ≤ ∑ i, w i*(m i-z)^2 :=
    sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have key : ∑ i, w i*(m i-z)^2 = (∑ i, w i*(m i)^2) - z^2 := by
    calc
      _ = ∑ i, (w i*(m i)^2-2*z*(w i*m i)+z^2*w i) := by
        refine sum_congr rfl fun i _ => ?_
        ring
      _ = _ := by
        rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, unit]
        change _ - 2*z*z + _ = _
        ring
  have eq : ∑ i, w i*(m i-1)^2 = (∑ i, w i*(m i)^2) - 2*z+1 := by
    calc
      _ = ∑ i, (w i*(m i)^2-2*(w i*m i)+w i) := by
        refine sum_congr rfl fun i _ => ?_
        ring
      _ = _ := by rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, unit]
  have le : ∑ i, w i*(b i)^2 ≤ ∑ i, w i*(m i)^2 :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hb i) (cap i) 2) (hw i)
  have bound : z^2 ≤ 16*(z-1)^2 := stopped stop
  linarith only [le, bound, sq, key, eq]

theorem interval_charge {a f d e p l x r : ℝ}
    (step : a ≤ 8*f+2*d+e) (der : f ≤ p*l+x+d/2)
    (excess : r = max (a-8*p*l) 0) (hx : 0 ≤ x) (hd : 0 ≤ d) (he : 0 ≤ e) :
    r ≤ 8*x+6*d+e := by
  rw [excess]
  exact max_le (by linarith) (by positivity)

theorem interval_square {r x y s c : ℝ} (hr : 0 ≤ r)
    (upper : r ≤ x+y) (root : x^2 ≤ 384*s*c) :
    r^2 ≤ 768*s*c+2*y^2 := by
  linarith only [pow_le_pow_left₀ hr upper 2, root, sq_nonneg (x-y)]

theorem root_square {x s d c : ℝ} (hc : 0 ≤ c) (hd : d ≤ s)
    (h : x^2 ≤ 512*(s/2+d/4)*c) :
    x^2 ≤ 384*s*c := by
  linarith only [h, mul_le_mul_of_nonneg_right hd hc]

theorem sum_of_squares (y : ι → ℝ) (h : ∀ i, 0 ≤ y i) :
    ∑ i, (y i)^2 ≤ (∑ i, y i)^2 := by
  rw [sq (∑ i, y i), mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right
    (single_le_sum (f := y) (fun j _ => h j) (mem_univ i)) (h i)

/-- The same estimate holds on every finite selection of intervals. -/
theorem band_bound (r x y c : ι → ℝ) {s d : ℝ}
    (hd : 0 ≤ d) (hs : d ≤ s)
    (hr : ∀ i, 0 ≤ r i) (hy : ∀ i, 0 ≤ y i) (hc : ∀ i, 0 ≤ c i)
    (upper : ∀ i, r i ≤ x i + y i)
    (root : ∀ i, (x i)^2 ≤ 512*(s/2+d/4)*c i)
    (curvature : ∑ i, c i ≤ d/4) (errors : ∑ i, y i ≤ 22*(d/4)) :
    ∑ i, (r i)^2 ≤ 256*s*d := by
  have h : ∑ i, (r i)^2 ≤ ∑ i, (768*s*c i+2*(y i)^2) :=
    sum_le_sum fun i _ => interval_square (hr i) (upper i) (root_square (hc i) hs (root i))
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h
  have e := pow_le_pow_left₀ (sum_nonneg (fun i _ => hy i)) errors 2
  linarith only [h, sum_of_squares y hy, e, mul_le_mul_of_nonneg_left curvature (hd.trans hs),
    mul_le_mul_of_nonneg_right hs hd, sq_nonneg d]

theorem predictor_mean {s d u z : ℝ} (hs : 0 < s) (hd0 : 0 ≤ d) (hd : d ≤ s/65536)
    (shift : u ≤ 65*s/64+z) (cs : z^2 ≤ d*u) (hu : 0 ≤ u) :
    u ≤ 9*s/8 := by
  have h : z ≤ u/16+4*d := by
    by_cases h : 0 < u
    · apply le_of_mul_le_mul_left _ h
      linarith only [cs, sq_nonneg (2*z-u/4)]
    · have h0 : u = 0 := le_antisymm (le_of_not_gt h) hu
      subst u
      have : z = 0 := by nlinarith
      subst z
      -- The zero-mass branch is handled before division.
      linarith
  linarith

theorem label_lower {s u a v : ℝ} (hs : 0 < s) (hv : 0 ≤ v) (ha : 63*s/128 ≤ a)
    (hu : u ≤ 9*s/8) (cs : a^2 ≤ v*u) : s/5 ≤ v := by
  apply le_of_mul_le_mul_left _ hs
  linarith only [pow_le_pow_left₀ (by positivity : 0 ≤ 63*s/128) ha 2, cs,
    mul_le_mul_of_nonneg_left hu hv, sq_nonneg s]

theorem excess_lower {s v w : ℝ} (hs : 0 < s) (half : s ≤ 1/2)
    (hv : s/5 ≤ v) (hw : v-s^2/4-4*s/63 ≤ w) :
    s/100 ≤ w := by
  linarith only [hs, hv, hw, mul_le_mul_of_nonneg_left half hs.le]

theorem half_mass {s d H m : ℝ} (hs : 0 < s) (hm : s/200 ≤ m)
    (cs : m^2 ≤ H*(256*s*d)) : s ≤ 10240000*H*d := by
  apply le_of_mul_le_mul_left _ hs
  linarith only [pow_le_pow_left₀ (by positivity : 0 ≤ s/200) hm 2, cs]

theorem degree_gap {x y : ℝ} (hx : 1/4 ≤ x) (hy : y ≤ 2*x/3) :
    1/12 ≤ x-y := by linarith

end
end LabelSpectrum
