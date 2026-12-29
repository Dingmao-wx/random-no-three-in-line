import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Algebra and finite estimates for the critical case in Section 8. -/
namespace Conditioning.EdgeCritical
open Real
noncomputable section

theorem exceptional_weight {j l w m : ℝ} (hj : 0 < j) (hl : 0 < l)
    (hm : 0 < m) (ht : l ≤ 2*j*w) :
    1/(m*j)^2 ≤ 4*w^2/(m^2*l^2) := by
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hl.le ht 2) (sq_nonneg m)]

theorem mesh_tail {m d w N : ℝ} (hm : 0 < m) (hd : 0 < d)
    (hn : 0 < N) (hw : w = m^2*d) (h : 1 ≤ N*m*d) :
    1/N^2 + m*d/N ≤ 2*d*w := by
  have h1 : 1/N ≤ m*d := (div_le_iff₀ hn).mpr (by linarith)
  subst w
  rw [show 1/N^2 = (1/N)^2 by ring, show m*d/N = m*d*(1/N) by ring]
  linarith only [pow_le_pow_left₀ (by positivity : 0 ≤ 1/N) h1 2,
    mul_le_mul_of_nonneg_left h1 (mul_pos hm hd).le]

theorem reciprocal_log {q y b : ℝ} (hq : 0 < q) (hy : 0 < y) (hb : 0 < b) :
    1/((b*q)*|1/y-1/q|) = y/(b*|y-q|) := by
  by_cases h : y = q
  · simp [h]
  rw [show 1/y-1/q = -(y-q)/(q*y) by field_simp; ring_nf; simp, abs_div, abs_neg,
    abs_of_pos (mul_pos hq hy)]
  have hd : 0 < |y-q| := abs_pos.mpr (sub_ne_zero.mpr h)
  field_simp
  ring

/-- Normalization of the two logarithms, entropy curvature and active rays. -/
theorem slope_constant {x A L l r S T R : ℝ}
    (hx : 0 < x) (hu : x < 1) (ha : 0 < A) :
    A*((L+1+l)/x+(L+1+r)/(1-x)+1/(x*(1-x))+S+T)-(2+R) =
      A/(x*(1-x))*(L+2+(1-x)*l+x*r+x*(1-x)*(S+T-(2+R)/A)) := by
  have h : 0 < 1-x := by linarith
  field_simp
  ring

theorem strictly_increasing_ray {s t : ℝ} (hs : 0 ≤ s) (ht : s < t) :
    1-1/(1+s)^2 < 1-1/(1+t)^2 := by
  have h : 0 < 1+s := by linarith
  exact sub_lt_sub_left (one_div_lt_one_div_of_lt (by positivity) (by nlinarith)) _

theorem ray_tail {s : ℝ} (hs : 0 ≤ s) :
    1-1/(1+s)^2 ≤ 2*s := by
  have h : 0 < 1+s := by linarith
  rw [sub_le_iff_le_add', ← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
  nlinarith [pow_nonneg hs 3]

theorem reflection_loss {e H Y : ℝ} (hh : 0 < H) :
    Y - 4*e*(H-e)/H^2*Y = Y*((H-2*e)/H)^2 := by
  field_simp
  ring

theorem absorb_linear {Y : ℝ} (hy : 0 < Y) (a z : ℝ) :
    a*|z|-Y*z^2 ≤ a^2/(4*Y) := by
  apply (le_div_iff₀ (by positivity)).mpr
  have h := sq_nonneg (a-2*Y*|z|)
  have eq := congrArg (fun t : ℝ => 4*Y^2*t) (sq_abs z)
  dsimp only at eq
  linarith only [h, eq]

/-- Absolute determinant one is the only arithmetic input here. -/
theorem cf_error {p b r s t : ℝ} (hb : 0 < b) (ht : 0 < t) (hs : 0 ≤ s)
    (det : |b*r-p*s| = 1) :
    1/(b^2*|(p*t+r)/(b*t+s)-p/b|) = t+s/b := by
  have h : 0 < b*t+s := by positivity
  rw [show (p*t+r)/(b*t+s)-p/b = (b*r-p*s)/(b*(b*t+s)) by field_simp; ring,
    abs_div, det, abs_of_pos (mul_pos hb h)]
  field_simp
  ring

theorem nonconvergent_distance {q b e : ℝ} (hb : 0 < b) (hq : q ≤ b)
    (he : 0 ≤ e) (sep : 1 ≤ q*(b*e)+b*(b*e)) :
    1/(2*b^2) ≤ e := by
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [sep, mul_le_mul_of_nonneg_right hq (mul_nonneg hb.le he)]

theorem digit_prescription {a b u v target err : ℝ} (ha : 0 < a)
    (digit : b = 2*a*target-u-v)
    (tail : ℝ) (approx : |tail-u| ≤ err) :
    |(b+tail+v)/(2*a)-target| ≤ err/(2*a) := by
  rw [show (b+tail+v)/(2*a)-target = (tail-u)/(2*a) by rw [digit]; field_simp; ring,
    abs_div, abs_of_pos (by positivity : 0 < 2*a)]
  exact div_le_div_of_nonneg_right approx (by positivity)

theorem active_ray {x : ℝ} (hx : 0 < x) (hu : x < 1/2) :
    max x (1/2) < 1-x ∧ 1/(1-x) < 2 := by
  constructor
  · exact max_lt (by linarith) (by linarith)
  · exact (div_lt_iff₀ (by linarith : 0 < 1-x)).mpr (by linarith)

end
end Conditioning.EdgeCritical
