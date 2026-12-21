import RandomGrid.AlmostSure

/-! Almost sure number of solutions and overlap below the threshold. -/
namespace RandomGrid
open Filter Finset Topology Real Coupling MeasureTheory
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℕ → ℝ} {R : (n : ℕ) → Ω → Finset (Point n)}
    {k : ℕ → ℕ} {γ x δ b : ℝ}

omit [IsProbabilityMeasure μ] in
theorem ae_tendsto_real {f : Ω → ℕ → ℝ}
    (hl : ∀ a < x, ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, a < f ω n)
    (hu : ∀ a > x, ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, f ω n < a) :
    ∀ᵐ ω ∂μ, Tendsto (f ω) atTop (𝓝 x) := by
  let e : ℕ → ℝ := fun i => 1 / ((i:ℝ)+1)
  have he : ∀ i, 0 < e i := fun i => by unfold e; positivity
  have ha : ∀ᵐ ω ∂μ, ∀ i, ∀ᶠ n in atTop, x - e i < f ω n ∧ f ω n < x + e i := by
    rw [ae_all_iff]
    intro i
    filter_upwards [hl _ (sub_lt_self x (he i)), hu _ (lt_add_of_pos_right x (he i))]
      with ω h₁ h₂ using h₁.and h₂
  filter_upwards [ha] with ω hω
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨i,hi⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε).exists
  have hh : e i < ε := hi
  filter_upwards [hω i] with n hn
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hn.1,hn.2]

theorem CountInputs.ae_lower (H : CountInputs γ) (hg : 0 ≤ γ) (h : Regime p)
    (law : BernLaw μ p R) (hx : 0 < x) (hs : γ*x^2 < 1)
    (hk : Tendsto (fun n => (k n : ℝ) / scale p n) atTop (𝓝 x)) (hb : b < rate γ x) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, exp (b * speed p n) ≤ (Z (R n ω) (k n) : ℝ) := by
  simp only [← not_lt]
  apply law.avoid h zero_lt_one (fun n W => (Z W (k n) : ℝ) < exp (b * speed p n))
  filter_upwards [H.lower_deviation hg h hx hs hk hb 1] with n hn using hn.le

theorem CountInputs.ae_upper (H : CountInputs γ) (h : Regime p)
    (law : BernLaw μ p R) (hx : 0 < x)
    (hk : Tendsto (fun n => (k n : ℝ) / scale p n) atTop (𝓝 x)) (hb : rate γ x < b) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, (Z (R n ω) (k n) : ℝ) < exp (b * speed p n) := by
  apply law.markov h (fun n W => (Z W (k n) : ℝ)) (fun _ _ => Nat.cast_nonneg _) _ hb
  simpa only [UpperRate, avg, layerMoment, Real.rpow_one] using (H.mean p k x h hx hk).2

theorem CountInputs.ae_count (H : CountInputs γ) (hg : 0 ≤ γ) (h : Regime p)
    (law : BernLaw μ p R) (hx : 0 < x) (hs : γ*x^2 < 1)
    (hk : Tendsto (fun n => (k n : ℝ) / scale p n) atTop (𝓝 x)) :
    ∀ᵐ ω ∂μ, (∀ᶠ n in atTop, 0 < Z (R n ω) (k n)) ∧
      Tendsto (fun n => log (Z (R n ω) (k n) : ℝ) / speed p n) atTop (𝓝 (rate γ x)) := by
  have hp : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, (0:ℝ) < Z (R n ω) (k n) := by
    filter_upwards [H.ae_lower hg h law hx hs hk (sub_lt_self _ zero_lt_one)] with ω hω
    filter_upwards [hω] with n hn using (exp_pos _).trans_le hn
  rw [Filter.eventually_and]
  constructor
  · simpa only [Nat.cast_pos] using hp
  · apply ae_tendsto_real (f := fun ω n => log (Z (R n ω) (k n) : ℝ) / speed p n)
    · intro a ha
      obtain ⟨b',hab,hb⟩ := exists_between ha
      filter_upwards [H.ae_lower hg h law hx hs hk hb] with ω hω
      filter_upwards [hω, h.speed_top.eventually_gt_atTop 0] with n hn hv
      have hh := log_le_log (exp_pos _) hn
      rw [log_exp] at hh
      exact hab.trans_le ((le_div_iff₀ hv).mpr hh)
    · intro a ha
      filter_upwards [hp, H.ae_upper h law hx hk ha] with ω hp' hω
      filter_upwards [hω, hp', h.speed_top.eventually_gt_atTop 0] with n hn hpn hv
      have hh := log_lt_log hpn hn
      rw [log_exp] at hh
      exact (div_lt_iff₀ hv).mpr hh

end
end RandomGrid
