import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Deterministic ingredients of Grid Section 22 and Witness Moments Section 9. -/

namespace StratifiedMoments
open Finset
noncomputable section

def rem3 (x w : ℝ) : ℝ := (x-w)^2 * (x+2*w)

theorem tangent (x w : ℝ) :
    x^3 = 3*w^2*x - 2*w^3 + rem3 x w := by
  unfold rem3
  ring

theorem rem3_pos {x w : ℝ} (hx : 0 ≤ x) (hw : 0 ≤ w) : 0 ≤ rem3 x w := by
  unfold rem3
  positivity

theorem rem3_mono {c x w : ℝ} (hw : 0 ≤ w) (hc : w ≤ c) (hx : c ≤ x) :
    rem3 c w ≤ rem3 x w := by
  have h : 0 ≤ c := hw.trans hc
  exact mul_le_mul (pow_le_pow_left₀ (sub_nonneg.mpr hc) (sub_le_sub_right hx w) 2)
    (by linarith) (by linarith) (sq_nonneg _)

/-- Equation (22.8). The mass c itself need not be bounded by w. -/
theorem clipped_cubic {x y c w : ℝ} (hx : c ≤ x) (hy : c ≤ y)
    (hc : 0 ≤ c) (hw : 0 ≤ w) :
    3*w^2*(x+y-c) - 4*w^3 + 3*(w^2-(min c w)^2)*c + 2*(min c w)^3 ≤
      x^3+y^3-c^3 := by
  have h₁ := rem3_pos (hc.trans hx) hw
  have h₂ := rem3_pos (hc.trans hy) hw
  rcases le_total c w with h | h
  · rw [min_eq_left h]
    linarith only [tangent x w, tangent y w, h₁, h₂]
  · rw [min_eq_right h]
    linarith only [tangent x w, tangent y w, tangent c w, rem3_mono hw h hx, h₂]

/-- Error from the shifted test close to full overlap. -/
theorem shift_loss {v g w : ℝ} (hv : 0 ≤ v) (hg : 0 ≤ g)
    (hv' : v ≤ w) (hg' : g ≤ w) :
    w*(w-g)^2 ≤ 6*w^2*(w-v) + 2*rem3 v g := by
  have hw := hv.trans hv'
  have h₃ : 0 ≤ (w-v)*(w-(v-g))*(w+(v-g)) := by
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  unfold rem3
  linarith only [mul_nonneg hw (sq_nonneg (w-2*v+g)),
    mul_nonneg hg (sq_nonneg (v-g)), mul_nonneg (mul_nonneg hw (sub_nonneg.mpr hv')) hv,
    h₃, mul_nonneg (sq_nonneg w) (sub_nonneg.mpr hv')]

variable {ι : Type*} [Fintype ι]

/-- The variational mass bound from row capacities and complementary prices. -/
theorem price_budget {σ : Type*} [Fintype σ] (a z zopt D : ι → ℝ)
    (u : ι → σ → ℝ) (y cap : σ → ℝ)
    (hy : ∀ s, 0 ≤ y s) (feas : ∀ s, ∑ i, z i * u i s ≤ cap s)
    (tight : ∀ s, y s * cap s = y s * ∑ i, zopt i * u i s)
    (price : ∀ i, D i = ∑ s, y s * u i s)
    (stat : ∀ i, a i = zopt i * D i) :
    ∑ i, z i * D i ≤ ∑ i, a i := by
  simp_rw [stat, price, mul_sum]
  rw [sum_comm, sum_comm (s := (univ : Finset ι))]
  refine sum_le_sum fun s _ => ?_
  calc
    _ = y s * ∑ i, z i * u i s := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    _ ≤ y s * cap s := mul_le_mul_of_nonneg_left (feas s) (hy s)
    _ = _ := by
      rw [tight, mul_sum]
      exact sum_congr rfl fun i _ => by ring

/-- Equation (9.1) before taking the infimum. All real orders above one. -/
theorem transfer (a z D : ι → ℝ) {r m : ℝ} (hr : 1 < r)
    (ha : ∀ i, 0 ≤ a i) (hz : ∀ i, 0 < z i) (hd : ∀ i, 0 ≤ D i)
    (budget : ∑ i, z i * D i ≤ m) :
    ∑ i, a i * D i ^ (1 - 1/r) ≤
      m ^ (1 - 1/r) * (∑ i, a i ^ r * z i ^ (1-r)) ^ (1/r) := by
  let s := 1 - 1/r
  have hr0 : 0 < r := by linarith
  have hs : 0 < s := sub_pos.mpr ((div_lt_iff₀ hr0).mpr (by linarith))
  have hsr : s*r = r-1 := by
    dsimp [s]
    field_simp
  have hcon : r.HolderConjugate s⁻¹ := by
    rw [Real.holderConjugate_iff, inv_inv]
    exact ⟨hr, by simp [s]⟩
  let f := fun i => (z i * D i) ^ s
  let g := fun i => a i / (z i ^ s)
  have hf (i : ι) : 0 ≤ f i :=
    Real.rpow_nonneg (mul_nonneg (hz i).le (hd i)) _
  have hg (i : ι) : 0 ≤ g i :=
    div_nonneg (ha i) (Real.rpow_nonneg (hz i).le _)
  have hfg (i : ι) : f i * g i = a i * D i ^ s := by
    dsimp [f,g]
    rw [Real.mul_rpow (hz i).le (hd i)]
    have hne := (Real.rpow_pos_of_pos (hz i) s).ne'
    field_simp
    ring
  have hfp (i : ι) : (f i) ^ s⁻¹ = z i * D i := by
    dsimp [f]
    rw [← Real.rpow_mul (mul_nonneg (hz i).le (hd i)), mul_inv_cancel₀ hs.ne',
      Real.rpow_one]
  have hgp (i : ι) : (g i) ^ r = a i ^ r * z i ^ (1-r) := by
    dsimp [g]
    rw [Real.div_rpow (ha i) (Real.rpow_nonneg (hz i).le _),
      ← Real.rpow_mul (hz i).le, hsr, show 1-r = -(r-1) by ring,
      Real.rpow_neg (hz i).le, div_eq_mul_inv]
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg univ hcon.symm
    (fun i _ => hf i) (fun i _ => hg i)
  simp_rw [hfg, hfp, hgp, one_div (s⁻¹), inv_inv] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (sum_nonneg fun i _ => mul_nonneg (hz i).le (hd i)) budget hs.le)
    (Real.rpow_nonneg (sum_nonneg fun i _ => mul_nonneg
      (Real.rpow_nonneg (ha i) r) (Real.rpow_nonneg (hz i).le _)) _))

/-- A lower quantile of f gives the cheapest submeasure of a given mass.
The comparison allows lost mass and a shifted test. Here X dominates c
and a reference w dominates v, with v chosen at the lower quantile. -/
theorem quantile (X w c v f : ι → ℝ) (y shift loss err : ℝ)
    (unitX : ∑ i, X i = 1) (unitW : ∑ i, w i = 1)
    (hc : ∀ i, 0 ≤ c i) (sub : ∀ i, c i ≤ X i)
    (hy : 0 ≤ y) (mass : (∑ i, v i) - loss ≤ ∑ i, c i)
    (fill : ∀ i, v i * (y-f i) = w i * max (y-f i) 0)
    (test : ∑ i, X i * (max (y-f i) 0 - shift) ≤
      (∑ i, w i * (max (y-f i) 0 - shift)) + err) :
    (∑ i, v i * f i) - err - loss*y ≤ ∑ i, c i * f i := by
  have h : ∑ i, c i * (y-f i) ≤ ∑ i, X i * max (y-f i) 0 := by
    refine sum_le_sum fun i _ => ?_
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (hc i)).trans
      (mul_le_mul_of_nonneg_right (sub i) (le_max_right _ _))
  have he : ∑ i, v i * (y-f i) = ∑ i, w i * max (y-f i) 0 :=
    sum_congr rfl (fun i _ => fill i)
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, unitX, unitW] at test
  simp only [mul_sub, sum_sub_distrib, ← sum_mul] at h he
  linarith only [h, he, test, mul_le_mul_of_nonneg_right mass hy]

/-- Saving the remainder when replacing the line mass v by the net g. -/
theorem net_identity (v g w : ι → ℝ) :
    (∑ i, v i * (3 * (w i ^ 2 - g i ^ 2))) + 2 * ∑ i, g i ^ 3 =
    3 * (∑ i, v i * w i ^ 2) - (∑ i, v i ^ 3) + ∑ i, rem3 (v i) (g i) := by
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold rem3
  ring

/-- Cancellation before estimating a small overlap bonus. -/
theorem cancel (a D J H α : ℝ) :
    (2-α)*(H+3*a*D*J) + (-4+2*α)*a*D*J = (2-α)*(H+a*D*J) := by
  ring

/-- After interpolating a rare level with t = c/d, its exponent is negative. -/
theorem rare_level {c d C u : ℝ} (hd : 0 < d) (hu : 0 ≤ u)
    (ht : c/d ≤ 1/4) (hC : C*c ≤ 1/8) :
    (1-c/d)*(-u/2) + (c/d)*(C*d*u) ≤ -u/4 := by
  have he : (c/d)*(C*d*u) = C*c*u := by
    field_simp
    ring
  rw [he]
  linarith only [mul_le_mul_of_nonneg_right ht hu, mul_le_mul_of_nonneg_right hC hu]

end
end StratifiedMoments
