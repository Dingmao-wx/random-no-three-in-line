import ShortSupply

/-! Uniform amplification by a fixed short-line cutoff. -/
namespace Conditioning.Square
open Finset Real Filter Topology RandomGrid RandomGrid.Scan Decouple Stein
noncomputable section
open scoped Classical
variable {n : ℕ} {p c C d μ : ℝ} {x y : Point n} (K : ℕ)

def logLift (K : ℕ) (p : ℝ) (x : Point n) :=
  -log (∏ L ∈ shortLines K x, factor p L.card)

theorem long_ratio (hp : 0 ≤ p) (hu : p ≤ 1/2) (x : Point n) :
    longProb K p x = siteProb p x * Real.exp (logLift K p x) := by
  have hs : 0 < ∏ L ∈ shortLines K x, factor p L.card :=
    prod_pos fun _ _ => factor_positive hp hu _
  have he : siteProduct x p = (∏ L ∈ longLines K x, factor p L.card) *
      ∏ L ∈ shortLines K x, factor p L.card := by
    rw [longLines,shortLines,prod_filter_mul_prod_filter_not]
    rfl
  rw [siteProb,he,logLift,Real.exp_neg,Real.exp_log hs,← mul_assoc,mul_assoc,
    mul_inv_cancel₀ hs.ne',mul_one]
  rfl

theorem lift_bound (x : Point n) (hd : 0 ≤ d) (hu : d/n ≤ 1/2) :
    |logLift K (d/n) x - (d/n)^2 * ↑(released K x)| ≤ 12*d^3 := by
  have hn := Nat.zero_lt_of_lt x.1.isLt
  have hs : (∑ L ∈ shortLines K x, (L.card:ℝ)^3) ≤ 18*(n:ℝ)^3 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans
      (grid_third x)
  rw [logLift,show ∀ a b : ℝ, -a - b = -(a+b) by intros; ring,abs_neg,released,Nat.cast_sum]
  refine (block_abs (shortLines K x) Finset.card (by positivity : 0 ≤ d/n) hu).trans ?_
  refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (2/3:ℝ)*(d/n)^3)).trans_eq ?_
  field_simp
  ring

def liftFloor (K : ℕ) (c C : ℝ) := Real.exp (c^2 * (6/π^2 * log (K:ℝ)) - 12*C^2 - 12*C^3)
def liftCeiling (K : ℕ) (C : ℝ) := Real.exp (C^2*K + 12*C^3)

theorem lift_lower (x : Point n) (hk : 0 < K) (hn : K ≤ n)
    (hc : 0 < c) (hd : c ≤ d) (hC : d ≤ C) (hu : d/n ≤ 1/2) :
    siteProb (d/n) x * liftFloor K c C ≤ longProb (K^2) (d/n) x := by
  have hp := hc.trans_le hd
  have h₀ := hk.trans_le hn
  rw [long_ratio _ (by positivity) hu,liftFloor]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (siteProb_pos _ (by positivity) hu).le
  have ha := mul_le_mul_of_nonneg_left (released_lower K x hk hn) (sq_nonneg (d/n))
  rw [← mul_assoc,show (d/n)^2 * (n:ℝ)^2 = d^2 by field_simp] at ha
  have hlog : 0 ≤ log (K:ℝ) := Real.log_nonneg (by exact_mod_cast hk)
  linarith only [ha,(abs_le.mp (lift_bound (K^2) x hp.le hu)).1,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le hd 2)
      (by positivity : 0 ≤ 6/π^2 * log (K:ℝ)),
    pow_le_pow_left₀ hp.le hC 2,pow_le_pow_left₀ hp.le hC 3]

theorem lift_upper (x : Point n) (hd : 0 < d) (hC : d ≤ C) (hu : d/n ≤ 1/2) :
    longProb K (d/n) x ≤ siteProb (d/n) x * liftCeiling K C := by
  have hn := Nat.zero_lt_of_lt x.1.isLt
  rw [long_ratio _ (by positivity) hu,liftCeiling]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (siteProb_pos _ (by positivity) hu).le
  have ha := mul_le_mul_of_nonneg_left (released_upper K x) (sq_nonneg (d/n))
  rw [show (d/n)^2 * (K*(n:ℝ)^2) = d^2*K by field_simp; ring] at ha
  linarith only [ha,(abs_le.mp (lift_bound K x hd.le hu)).2,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd.le hC 2) (Nat.cast_nonneg (α := ℝ) K),
    pow_le_pow_left₀ hd.le hC 3]

end
end Conditioning.Square
