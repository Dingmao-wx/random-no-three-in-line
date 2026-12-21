import RandomGrid.PrimalMinimum
import RandomGrid.FixedTypical

/-! Lemma 4 for both sampling laws, with γ defined from the actual
projected densities. Neither direction assumes full-grid counts. -/
namespace RandomGrid
open Directions Filter Topology Coupling Real MeasureTheory
noncomputable section

variable {p : ℕ → ℝ} {k b : ℕ → ℕ} {x q a : ℝ} {A : Set ℝ}

theorem lemma4 (h : Regime p) (hx : 0 < x)
    (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 x))
    (hq : 1 < q) (hu : q ≤ 2) (ha : IsClosed A)
    (hb : ∀ z ∈ Set.Icc (0:ℝ) x, z/x ∈ A → Phi gamma x q z ≤ a) :
    UpperRate (speed p) (restrictedMoment p k A q) a :=
  gamma_dual.upper h hx hk hq hu ha hb

theorem lemma4_fixed (h : Regime p) (hf : FixedSize p b) (hx : 0 < x)
    (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 x))
    (hq : 1 < q) (hu : q ≤ 2) (ha : IsClosed A)
    (hb : ∀ z ∈ Set.Icc (0:ℝ) x, z/x ∈ A → Phi gamma x q z ≤ a) :
    UpperRate (speed p) (fixedRestricted b k A q) a :=
  (gamma_dual.ranks h hx hk hq hu).fixed_moment h hf hx hk hq hu ha hb

theorem projection_cost (h : Regime p) (hx : 0 < x)
    (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 x)) (hq : 1 < q) (hu : q ≤ 2) :
    ProjectionLower gamma p k x q hq := gamma_dual.projection h hx hk hq hu

theorem mean_upper (h : Regime p) (hx : 0 < x)
    (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 x)) :
    UpperRate (speed p) (layerMoment p k 1) (rate gamma x) := by
  rw [mean_eq_weighted,gamma_eq]
  exact dual_mean h hx hk

theorem fixed_mean_upper (h : Regime p) (hf : FixedSize p b) (hx : 0 < x)
    (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 x)) :
    UpperRate (speed p) (fixedMean b k) (rate gamma x) := by
  rw [gamma_eq]
  intro ε he
  filter_upwards [dual_mean h hx hk ε he,hf.mean_bounds h hk] with n hn hu
  exact hu.2.trans hn

theorem count_of_lemma3
    (scan : ∀ (p : ℕ → ℝ) (k : ℕ → ℕ) (x : ℝ), Regime p → 0 < x →
      Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 x) → ScanLower gamma p k x) :
    CountInputs gamma := gamma_dual.count scan

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {R : (n : ℕ) → Ω → Finset (Point n)}

theorem ae_upper (h : Regime p) (law : BernLaw μ p R) (hx : 0 < x)
    (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 x)) (ha : rate gamma x < a) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, (Z (R n ω) (k n) : ℝ) < exp (a*speed p n) := by
  apply law.markov h (fun n W => (Z W (k n) : ℝ)) (fun _ _ => Nat.cast_nonneg _) _ ha
  simpa only [UpperRate,avg,layerMoment,Real.rpow_one] using mean_upper h hx hk

theorem fixed_ae_upper (h : Regime p) (hf : FixedSize p b) (law : FixedLaw μ b R) (hx : 0 < x)
    (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 x)) (ha : rate gamma x < a) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, (Z (R n ω) (k n) : ℝ) < exp (a*speed p n) := by
  apply law.markov hf h (fun n W => (Z W (k n) : ℝ)) (fun _ _ => Nat.cast_nonneg _) _ ha
  simpa only [UpperRate,avg,layerMoment,Real.rpow_one] using mean_upper h hx hk

theorem ae_threshold_upper (h : Regime p)
    (law : BernLaw μ p R ∨ ∃ B, FixedSize p B ∧ FixedLaw μ B R) (ha : threshold gamma < a) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, (M (R n ω) : ℝ)/scale p n < a := by
  obtain ⟨y,hy,hy'⟩ := exists_between ha
  obtain ⟨hs,hcrit⟩ := threshold_spec gamma_pos
  have hy0 := hs.trans hy
  have hab : 1 < gamma*y^2 := by
    rw [← hcrit]
    exact mul_lt_mul_of_pos_left (by nlinarith) gamma_pos
  have hneg : rate gamma y < 0 := by
    unfold rate
    nlinarith [mul_lt_mul_of_pos_right hab hy0]
  have hk := h.round_layer hy0
  have hh : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      (Z (R n ω) ⌈y * scale p n⌉₊ : ℝ) < exp (0*speed p n) := by
    rcases law with hl | ⟨B,hf,hl⟩
    · exact ae_upper h hl hy0 hk hneg
    · exact fixed_ae_upper h hf hl hy0 hk hneg
  filter_upwards [hh] with ω hω
  filter_upwards [hω,hk.eventually_lt_const hy',h.scale_top.eventually_gt_atTop 0] with n hz hn hm
  rw [zero_mul,exp_zero] at hz
  have hz' : Z (R n ω) ⌈y * scale p n⌉₊ < 1 := by exact_mod_cast hz
  have hM : M (R n ω) < ⌈y * scale p n⌉₊ := by
    rw [← not_le,← hit_iff]
    omega
  refine lt_trans (div_lt_div_of_pos_right ?_ hm) hn
  exact_mod_cast hM

end
end RandomGrid
