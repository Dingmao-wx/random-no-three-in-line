import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Selected steps for the local peak test, Section 8 of the edge law. -/
namespace Conditioning.EdgeLocal
open Real Finset
noncomputable section

/-- Separate the signed mesh sum and the absolute error of the weights. -/
theorem weighted_block {ι : Type*} (s : Finset ι) (d w : ι → ℝ) {u a b c : ℝ}
    (hu : 0 ≤ u) (hc : 0 ≤ c) (net : |∑ i ∈ s, d i| ≤ a)
    (mass : ∑ i ∈ s, |d i| ≤ b) (err : ∀ i ∈ s, |w i - u| ≤ c) :
    |∑ i ∈ s, w i * d i| ≤ u*a+c*b := by
  have split : ∑ i ∈ s, w i*d i =
      u*(∑ i ∈ s, d i) + ∑ i ∈ s, (w i-u)*d i := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [split]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg hu]
    exact mul_le_mul_of_nonneg_left net hu
  · apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left mass hc)
    rw [mul_sum]
    exact sum_le_sum fun i hi => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (err i hi) (abs_nonneg _)

theorem tail_budget {m N d : ℝ} (hm : 0 < m) (hn : m ≤ N) (hd : 1 ≤ m*N*d) :
    (1+m^2*d)/(m*N) + 1/N^2 + m*d/N ≤ 4*d := by
  have hN := hm.trans_le hn
  have h1 : 1/(m*N) ≤ d := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hp : 0 ≤ d := le_trans (by positivity) h1
  have h2 : 1/N^2 ≤ 1/(m*N) := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have h3 : m*d/N ≤ d := (div_le_iff₀ hN).mpr (by nlinarith)
  rw [show (1+m^2*d)/(m*N) = 1/(m*N)+m*d/N by field_simp; ring]
  linarith

theorem reciprocal_slopes {q y : ℝ} (hq : 0 < q) (hq' : q < 1)
    (hy : 0 < y) (hy' : y < 1) :
    -y*(1/y-1/q)+(1-y)*(1/(1-y)-1/(1-q)) = (y-q)/(q*(1-q)) := by
  have ha : 0 < 1-q := by linarith
  have hb : 0 < 1-y := by linarith
  field_simp
  ring

theorem ray_remainder {b z : ℝ} (h : b^3*z^2 ≤ 1) (hz : 0 ≤ z) :
    (b*z)^3 ≤ z := by
  linarith only [mul_le_mul_of_nonneg_right h hz]

theorem jump_scale {a b c : ℝ} (ha : 0 < a) (hb : a < b) (hc : 0 < c) :
    c^2*b/((b+c)*a*(b-a)) = (c^2/((a/b)*(1-a/b)))/(b*(b+c)) := by
  have hd : 0 < b := by linarith
  have he : 0 < b-a := by linarith
  have hf : 1-a/b = (b-a)/b := by field_simp
  rw [hf]
  field_simp
  ring

/-- The linear hinge remainder depends on the direction of approach. -/
theorem hinge_right {x q h : ℝ} (hx : x < q) :
    max (x+h-q) 0 - max (x-q) 0 = max (h-|x-q|) 0 := by
  rw [max_eq_right (by linarith : x-q ≤ 0), sub_zero, abs_of_neg (by linarith : x-q < 0)]
  ring_nf

theorem hinge_left {x q h : ℝ} (hx : q < x) :
    max (x+h-q) 0 - max (x-q) 0 - h = max (-h-|x-q|) 0 := by
  rw [max_eq_left (by linarith : 0 ≤ x-q), abs_of_pos (by linarith : 0 < x-q)]
  rcases le_total (x+h-q) 0 with h1|h1
  · rw [max_eq_right h1, max_eq_left (by linarith : 0 ≤ -h-(x-q))]
    ring
  · rw [max_eq_left h1, max_eq_right (by linarith : -h-(x-q) ≤ 0)]
    ring

theorem crossing_optimum {e H : ℝ} (he : 0 < e) (hH : 0 < H) :
    4*e*max (H-e) 0 ≤ H^2 ∧ (4*e*max (H-e) 0 = H^2 ↔ H = 2*e) := by
  rcases le_total (H-e) 0 with h|h
  · rw [max_eq_right h]
    constructor
    · nlinarith
    · constructor <;> intro <;> nlinarith
  · rw [max_eq_left h]
    constructor
    · nlinarith [sq_nonneg (H-2*e)]
    · constructor
      · intro eq
        have hz : (H-2*e)^2 = 0 := by linarith
        nlinarith
      · intro eq
        rw [eq]
        ring

def coefficient (k : ℝ) := -(6/π^2)/4+1/(8*k)

theorem threshold {k : ℝ} (hk : 0 < k) :
    coefficient k = (π^2-12*k)/(8*k*π^2) := by
  unfold coefficient
  have hp := Real.pi_pos
  field_simp
  ring

/-- The two defining inequalities for a finite punctured limit superior. -/
def UpperLimit (f : ℝ → ℝ) (L : ℝ) : Prop :=
  (∀ t > L, ∃ r > 0, ∀ h : ℝ, 0 < |h| → |h| < r → f h < t) ∧
  (∀ t < L, ∀ r > 0, ∃ h : ℝ, 0 < |h| ∧ |h| < r ∧ t < f h)

def ratio (U : ℝ → ℝ) (x C h : ℝ) :=
  (U (x+h) - U x)/(C*h^2*log (1/|h|))

theorem scale_pos {C h : ℝ} (hc : 0 < C) (ha : 0 < |h|) (hb : |h| < 1) :
    0 < C*h^2*log (1/|h|) := by
  have h0 := abs_pos.mp ha
  have hl := Real.log_pos ((lt_div_iff₀ ha).mpr (by linarith : 1*|h| < 1))
  positivity

theorem strict_peak {U : ℝ → ℝ} {x C k : ℝ} (hc : 0 < C)
    (ht : π^2/12 < k) (hs : UpperLimit (ratio U x C) (coefficient k)) :
    ∃ r > 0, ∀ h : ℝ, 0 < |h| → |h| < r → U (x+h) < U x := by
  have hp := Real.pi_pos
  have hk : 0 < k := by nlinarith
  have neg : coefficient k < 0 := by
    rw [threshold hk]
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  obtain ⟨r, hr, hu⟩ := hs.1 0 neg
  refine ⟨min r 1, by positivity, fun h ha hb => ?_⟩
  have h1 := hu h ha (lt_min_iff.mp hb).1
  unfold ratio at h1
  have h2 := (div_lt_iff₀ (scale_pos hc ha (lt_min_iff.mp hb).2)).mp h1
  linarith

theorem no_peak {U : ℝ → ℝ} {x C k : ℝ} (hc : 0 < C) (hk : 0 < k)
    (ht : k < π^2/12) (hs : UpperLimit (ratio U x C) (coefficient k)) :
    ∀ r > 0, ∃ h : ℝ, 0 < |h| ∧ |h| < r ∧ U x < U (x+h) := by
  have hp := Real.pi_pos
  have pos : 0 < coefficient k := by
    rw [threshold hk]
    exact div_pos (by linarith) (by positivity)
  intro r hr
  obtain ⟨h, ha, hb, hu⟩ := hs.2 0 pos (min r 1) (by positivity)
  refine ⟨h, ha, (lt_min_iff.mp hb).1, ?_⟩
  unfold ratio at hu
  have h2 := (lt_div_iff₀ (scale_pos hc ha (lt_min_iff.mp hb).2)).mp hu
  linarith

end
end Conditioning.EdgeLocal
