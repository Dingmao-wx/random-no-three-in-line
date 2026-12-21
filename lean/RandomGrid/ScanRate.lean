import RandomGrid.ScanRisk
import RandomGrid.CubicScale
import RandomGrid.EntropyReduction

/-! Converting the finite entropy cost to the limiting exponent.
This is an implication. Its hypothesis is the remaining scan estimate. -/
namespace RandomGrid.Scan
open Directions Real Filter Topology
noncomputable section

variable {p : ℕ → ℝ} {k : ℕ → ℕ} {x b : ℝ}
    {w : ∀ n, Point n → ℝ}

theorem cubic_limit (h : Regime p)
    (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 x))
    (hw : Tendsto (gridRate w) atTop (𝓝 b)) :
    Tendsto (fun n => (k n:ℝ)^3*tripleWeight (w n)/speed p n) atTop (𝓝 (b*x^3)) := by
  refine (hw.mul (hk.pow 3)).congr' ?_
  filter_upwards [h.cubic_scale,logN_top.eventually_gt_atTop 0,h.speed_top.eventually_gt_atTop 0,
    h.scale_top.eventually_gt_atTop 0] with n he hl hv hm
  rw [gridRate,div_pow,div_mul_div_comm,show logN n*scale p n^3 = (n:ℝ)^2*speed p n by
    rw [mul_comm,he]]
  have hn : n ≠ 0 := by intro h'; simp [h',logN] at hl
  field_simp
  ring

theorem site_limit (h : Regime p)
    (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 x)) :
    Tendsto (fun n => (k n:ℝ)/speed p n) atTop (𝓝 0) := by
  simpa only [speed,div_mul_eq_div_div] using hk.div_atTop h.grows

def CountCost (k : ℕ → ℕ) (w : ∀ n, Point n → ℝ) : Prop :=
  ∃ (A : ℝ) (a : ℕ → ℝ), Tendsto a atTop (𝓝 1) ∧ ∀ᶠ n in atTop,
    0 < fullCount k n ∧ freeLog n (k n) - (A*k n + a n*(k n:ℝ)^3*tripleWeight (w n)) ≤
      log (fullCount k n)

theorem cost_rate (h : Regime p) (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 x))
    (hw : Tendsto (gridRate w) atTop (𝓝 b)) (hc : CountCost k w) {z : ℝ}
    (hz : b*x^3 < z) :
    ∀ᶠ n in atTop, 0 < fullCount k n ∧ freeLog n (k n) - z*speed p n ≤ log (fullCount k n) := by
  obtain ⟨A,a,ha,he⟩ := hc
  have ht := ((site_limit h hk).const_mul A).add (ha.mul (cubic_limit h hk hw))
  simp only [mul_zero,one_mul,zero_add] at ht
  filter_upwards [he,ht.eventually_lt_const hz,h.speed_top.eventually_gt_atTop 0] with n hn hu hv
  refine ⟨hn.1,le_trans (sub_le_sub_left ?_ _) hn.2⟩
  change A*((k n:ℝ)/speed p n)+a n*((k n:ℝ)^3*tripleWeight (w n)/speed p n) < z at hu
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,← mul_assoc (a n)] at hu
  exact ((div_lt_iff₀ hv).mp hu).le

theorem lower_of_cost (h : Regime p) (hx : 0 < x)
    (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 x))
    (hc : ∀ (w : ∀ n, Point n → ℝ) (C : ℝ), ScanWeights w C → CountCost k w) :
    ScanLower gamma p k x := by
  intro ε he
  obtain ⟨v,C,b,hv,hb,ht⟩ := near_minimum_weights (div_pos he (pow_pos hx 3))
  apply cost_rate h hk ht (hc v C hv)
  have hh := mul_lt_mul_of_pos_right hb (pow_pos hx 3)
  rwa [add_mul,div_mul_cancel₀ _ (pow_pos hx 3).ne'] at hh

end
end RandomGrid.Scan
