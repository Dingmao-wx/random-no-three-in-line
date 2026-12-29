import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Separated cylinders and Hausdorff dimension, Section 8.3. -/
open scoped MeasureTheory ENNReal NNReal Topology
open MeasureTheory MeasureTheory.Measure Set Filter
namespace Conditioning.EdgeDimension
noncomputable section

section Tree
variable {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The measure may be rescaled in advance. No adjacent-scale ratio is required. -/
def SplitBounds (E : Set X) (μ : Measure X) (s : ℝ≥0) : Prop :=
  μ Eᶜ = 0 ∧ ∀ x ∈ E, ∃ (L : ℕ → ℝ≥0∞) (C : ℕ → Set X),
    Tendsto L atTop (𝓝 0) ∧ E ⊆ C 0 ∧
    (∀ n, μ (C n) ≤ L n ^ (s : ℝ)) ∧
    (∀ n, ∀ y ∈ E, y ∈ C n → edist x y < L n → y ∈ C (n+1))

variable {E : Set X} {μ : Measure X} {s : ℝ≥0}

omit [EMetricSpace X] [BorelSpace X] in
theorem supported_bound (h : μ Eᶜ = 0) {T F : Set X}
    (hsub : T ∩ E ⊆ F) : μ T ≤ μ F := by
  have hcover : T ⊆ F ∪ Eᶜ := by
    intro y hy
    by_cases he : y ∈ E
    · exact Or.inl (hsub ⟨hy, he⟩)
    · exact Or.inr he
  calc
    μ T ≤ μ (F ∪ Eᶜ) := measure_mono hcover
    _ ≤ μ F + μ Eᶜ := measure_union_le _ _
    _ = μ F := by rw [h, add_zero]

omit [BorelSpace X] in
theorem split_mass (h : SplitBounds E μ s) (T : Set X) :
    μ T ≤ EMetric.diam T ^ (s : ℝ) := by
  by_contra! hlarge
  obtain ⟨x, hx, he⟩ : (T ∩ E).Nonempty := by
    by_contra hn
    have hz : μ T ≤ μ (∅ : Set X) := supported_bound h.1
      (fun y hy => (hn ⟨y, hy⟩).elim)
    rw [measure_empty] at hz
    exact (not_lt_of_ge (hz.trans bot_le)) hlarge
  obtain ⟨L, C, hlim, hstart, hmass, hstep⟩ := h.2 x he
  have hall (n : ℕ) : T ∩ E ⊆ C n := by
    induction n with
    | zero => exact fun _ hy => hstart hy.2
    | succ n ih =>
      have hlt : EMetric.diam T < L n := by
        by_contra! hd
        exact (not_lt_of_ge ((supported_bound h.1 ih).trans
          ((hmass n).trans (ENNReal.rpow_le_rpow hd s.coe_nonneg)))) hlarge
      exact fun y hy => hstep n y hy.2 (ih hy)
        ((EMetric.edist_le_diam_of_mem hx hy.1).trans_lt hlt)
  have hzero : μ T ≤ (0 : ℝ≥0∞) ^ (s : ℝ) :=
    ge_of_tendsto (hlim.ennrpow_const (s : ℝ)) (Eventually.of_forall
      (fun n => (supported_bound h.1 (hall n)).trans (hmass n)))
  exact (not_lt_of_ge (hzero.trans (ENNReal.rpow_le_rpow bot_le s.coe_nonneg))) hlarge

theorem split_dimension (h : SplitBounds E μ s) (hpos : μ E ≠ 0) :
    (s : ℝ≥0∞) ≤ dimH E := by
  have hdom := le_hausdorffMeasure (s : ℝ) μ 1 one_pos
    (fun T _ => split_mass h T)
  apply le_dimH_of_hausdorffMeasure_ne_zero
  intro hz
  exact hpos (le_antisymm ((hdom E).trans_eq hz) bot_le)

end Tree

theorem full_dimension {S : Set ℝ}
    (h : ∀ s : ℝ≥0, 0 < s → s < 1 →
      ∃ (E : Set ℝ) (μ : Measure ℝ), E ⊆ S ∧ μ E ≠ 0 ∧ SplitBounds E μ s) :
    dimH S = 1 := by
  apply le_antisymm ((dimH_mono (subset_univ S)).trans_eq Real.dimH_univ)
  by_contra! hlt
  obtain ⟨s, hs, h1⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
  have hs0 : 0 < s := by
    exact ENNReal.coe_pos.mp (bot_le.trans_lt hs)
  obtain ⟨E, μ, hsub, hp, ht⟩ := h s hs0 (ENNReal.coe_lt_one_iff.mp h1)
  exact (not_lt_of_ge ((split_dimension ht hp).trans (dimH_mono hsub))) hs

theorem cylinder_distance {p a b d z w : ℝ} (hb : 0 < b) (hd : 0 ≤ d)
    (hz : 0 ≤ z) (hw : 0 ≤ w) (det : |a*b-p*d| = 1) :
    |(p+a*z)/(b+d*z)-(p+a*w)/(b+d*w)| =
      |z-w|/((b+d*z)*(b+d*w)) := by
  have h1 : 0 < b+d*z := by positivity
  have h2 : 0 < b+d*w := by positivity
  rw [show (p+a*z)/(b+d*z)-(p+a*w)/(b+d*w) =
    ((a*b-p*d)*(z-w))/((b+d*z)*(b+d*w)) by field_simp; ring,
    abs_div, abs_mul, det, one_mul, abs_of_pos (mul_pos h1 h2)]

theorem gap_scale {b d z w g : ℝ} (hb : 0 < b) (hd : 0 ≤ d) (hu : d ≤ b)
    (hz : z ∈ Icc (0 : ℝ) 1) (hw : w ∈ Icc (0 : ℝ) 1)
    (hg : 0 ≤ g) (hs : g ≤ |z-w|) :
    g/(4*b^2) ≤ |z-w|/((b+d*z)*(b+d*w)) := by
  have h1 : 0 < b+d*z := add_pos_of_pos_of_nonneg hb (mul_nonneg hd hz.1)
  have h2 : 0 < b+d*w := add_pos_of_pos_of_nonneg hb (mul_nonneg hd hw.1)
  have hm (v : ℝ) (hv : v ≤ 1) : b+d*v ≤ 2*b := by
    linarith [mul_le_mul_of_nonneg_left hv hd]
  have he : (b+d*z)*(b+d*w) ≤ 4*b^2 := by
    linarith only [mul_le_mul (hm z hz.2) (hm w hw.2) h2.le (by positivity)]
  exact div_le_div₀ (hg.trans hs) hs (mul_pos h1 h2) he

theorem minimum_derivative {b d : ℝ} (hb : 0 < b) (hd : 0 ≤ d) (hu : d ≤ b) :
    1/(b*(b+d))/2 ≤ 1/(b+d)^2 := by
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hu (show 0 ≤ b+d by positivity)]

/-- A leading term at least twice the error survives comparison of the roots. -/
theorem parameter_gap {u v g M x y : ℝ} (hM : 0 < M)
    (hmain : 2*g ≤ |u|) (herr : |v-u| ≤ g) (hslope : |v| ≤ M*|x-y|) :
    g/M ≤ |x-y| := by
  apply (div_le_iff₀ hM).mpr
  have htri : |u| ≤ |v| + |v-u| := by
    have h := abs_sub_le u v 0
    rwa [sub_zero, sub_zero, abs_sub_comm u v, add_comm] at h
  linarith

theorem simple_order {r : ℕ}
    (ratio : (2:ℝ)^r = 2) : r = 1 := by
  exact (pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective
    (by simpa using ratio : (2:ℝ)^r = 2^1)

theorem weight_bound {Z C P D loss len : ℝ} {k : ℕ}
    (hz : 0 < Z) (hl : 0 ≤ len)
    (hprod : D ≤ loss*len) (hbudget : loss ≤ C*Z^k)
    (hprob : P = D/Z^k) : P ≤ C*len := by
  rw [hprob, div_le_iff₀ (pow_pos hz k)]
  linarith only [hprod, mul_le_mul_of_nonneg_right hbudget hl]

end
end Conditioning.EdgeDimension
