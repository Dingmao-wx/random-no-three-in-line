import RandomGrid.RateGap
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Measure.Real

/-! Summable exceptions without any independence assumptions across sizes. -/
namespace RandomGrid
open Filter Finset Topology Real Coupling MeasureTheory
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℕ → ℝ} {R : (n : ℕ) → Ω → Finset (Point n)}

def BernLaw (μ : Measure Ω) (p : ℕ → ℝ) (R : (n : ℕ) → Ω → Finset (Point n)) : Prop :=
  ∀ᶠ n in atTop, ∀ A : Finset (Point n) → Prop,
    μ.real {ω | A (R n ω)} = prob (grid n) (p n) A

theorem Regime.summable_exp (h : Regime p) {c : ℝ} (hc : 0 < c) :
    Summable (fun n => exp (-(c * speed p n))) := by
  apply Summable.of_norm_bounded_eventually (fun n : ℕ => 1 / (n:ℝ)^2)
    (Real.summable_one_div_nat_pow.mpr (by norm_num))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [h.speed_over_log.eventually_ge_atTop (2/c),
    logN_top.eventually_gt_atTop 0, eventually_gt_atTop (0:ℕ)] with n hv hl hn
  have he : 2 * logN n ≤ c * speed p n := by
    have hh := (div_le_iff₀ hc).mp hv
    rw [div_mul_eq_mul_div, le_div_iff₀ hl, mul_comm (speed p n)] at hh
    exact hh
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_neg, one_div]
  apply inv_anti₀ (by positivity)
  have ha := exp_le_exp.mpr he
  rw [two_mul, exp_add, logN, exp_log (by positivity : (0:ℝ)<n), ← pow_two] at ha
  exact ha

theorem Regime.ae_avoid (h : Regime p) {c : ℝ} (hc : 0 < c) (E : ℕ → Set Ω)
    (he : ∀ᶠ n in atTop, μ.real (E n) ≤ exp (-(c * speed p n))) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∉ E n := by
  have hn : ∀ n, 0 ≤ μ.real (E n) := fun _ => ENNReal.toReal_nonneg
  have hs : Summable (fun n => μ.real (E n)) := by
    apply Summable.of_norm_bounded_eventually _ (h.summable_exp hc)
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [he] with n hh
    rwa [Real.norm_eq_abs, abs_of_nonneg (hn n)]
  apply ae_eventually_not_mem
  have heq := ENNReal.ofReal_tsum_of_nonneg hn hs
  simp only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)] at heq
  rw [← heq]
  exact ENNReal.ofReal_ne_top

theorem BernLaw.avoid (law : BernLaw μ p R) (h : Regime p) {c : ℝ} (hc : 0 < c)
    (A : (n : ℕ) → Finset (Point n) → Prop)
    (ha : ∀ᶠ n in atTop, prob (grid n) (p n) (A n) ≤ exp (-(c * speed p n))) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ¬ A n (R n ω) := by
  apply h.ae_avoid hc (fun n => {ω | A n (R n ω)})
  filter_upwards [law,ha] with n hl hn
  exact (hl (A n)).le.trans hn

def avg (p : ℕ → ℝ) (F : (n : ℕ) → Finset (Point n) → ℝ) (n : ℕ) :=
  ∑ W ∈ (grid n).powerset, bern (grid n) (p n) W * F n W

theorem markov_grid {n : ℕ} {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1)
    (F : Finset (Point n) → ℝ) (hf : ∀ W, 0 ≤ F W) (t : ℝ) :
    prob (grid n) u (fun W => t ≤ F W) * t ≤
      ∑ W ∈ (grid n).powerset, bern (grid n) u W * F W := by
  rw [prob_bern, sum_mul, sum_filter]
  apply sum_le_sum
  intro W _
  have hw := bern_nonneg hu.1 hu.2 (grid n) W
  split
  next ht => exact mul_le_mul_of_nonneg_left ht hw
  next => exact mul_nonneg hw (hf W)

theorem BernLaw.markov (law : BernLaw μ p R) (h : Regime p)
    (F : (n : ℕ) → Finset (Point n) → ℝ) (hf : ∀ n W, 0 ≤ F n W)
    {a b : ℝ} (hu : UpperRate (speed p) (avg p F) a) (hb : a < b) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, F n (R n ω) < exp (b * speed p n) := by
  have hc : 0 < (b-a)/2 := by linarith
  simp only [← not_le]
  apply law.avoid h hc (fun n W => exp (b * speed p n) ≤ F n W)
  filter_upwards [h.prob, hu _ hc] with n hp hh
  apply le_of_mul_le_mul_right _ (exp_pos (b * speed p n))
  refine (markov_grid hp (F n) (hf n) _).trans (hh.trans ?_)
  rw [← exp_add]
  exact le_of_eq (congrArg exp (by ring))

end
end RandomGrid
