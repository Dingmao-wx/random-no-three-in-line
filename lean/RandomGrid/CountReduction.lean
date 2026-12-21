import RandomGrid.Tilt

/-! The independent-grid counting theorem reduced to the mean formula
and the overlap upper estimate. Neither analytic input is postulated. -/
namespace RandomGrid
open Finset Real Filter Topology Coupling
noncomputable section

def restrictedMoment (p : ℕ → ℝ) (k : ℕ → ℕ) (A : Set ℝ) (q : ℝ) (n : ℕ) :=
  ∑ R ∈ (grid n).powerset, bern (grid n) (p n) R *
    U (layer R (k n)) (fun r => (r:ℝ) / k n ∈ A) (q-1)

theorem restricted_univ (p : ℕ → ℝ) (k : ℕ → ℕ) {q : ℝ} (hq : 1 < q) :
    restrictedMoment p k Set.univ q = layerMoment p k q := by
  funext n
  unfold restrictedMoment layerMoment
  apply sum_congr rfl
  intro R _
  change _ * U _ (fun _ => True) _ = _
  rw [U_all _ (sub_pos.mpr hq), show 1+(q-1)=q by ring]
  rfl

/-- Equation (12) and the exponential bound of Lemma 4. Its upper rate
formulation avoids a supremum of the empty set. -/
structure CountInputs (γ : ℝ) : Prop where
  mean : ∀ (p : ℕ → ℝ) (k : ℕ → ℕ) (s : ℝ), Regime p → 0 < s →
    Tendsto (fun n => (k n : ℝ) / scale p n) atTop (𝓝 s) →
    ExactRate (speed p) (layerMoment p k 1) (rate γ s)
  moment : ∀ (p : ℕ → ℝ) (k : ℕ → ℕ) (s : ℝ), Regime p → 0 < s →
    Tendsto (fun n => (k n : ℝ) / scale p n) atTop (𝓝 s) →
    ∀ (q : ℝ), 1 < q → q ≤ 2 → ∀ (A : Set ℝ), IsClosed A →
    ∀ (b : ℝ), (∀ z ∈ Set.Icc (0:ℝ) s, z / s ∈ A → Phi γ s q z ≤ b) →
    UpperRate (speed p) (restrictedMoment p k A q) b

variable {γ x y α : ℝ} {p : ℕ → ℝ} {k j : ℕ → ℕ}

theorem below_order (hg : 0 ≤ γ) (hx : 0 < x) (hsub : γ*x^2 < 1) :
    ∃ q : ℝ, 1 < q ∧ q ≤ 2 ∧ StrictAntiOn (Phi γ x q) (Set.Icc 0 x) := by
  have h : ∀ᶠ q in 𝓝[>] (1:ℝ), 1 < q ∧ q ≤ 2 ∧
      StrictAntiOn (Phi γ x q) (Set.Icc 0 x) := by
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (show (1:ℝ)<2 by norm_num)).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi 1)), phase_below hg hx.le hsub] with q hq hu ha
    exact ⟨hq,hu.le,ha⟩
  exact h.exists

theorem CountInputs.below_moment (H : CountInputs γ)
    (hg : 0 ≤ γ) (h : Regime p) (hx : 0 < x) (hsub : γ*x^2 < 1)
    (hk : Tendsto (fun n => (k n : ℝ) / scale p n) atTop (𝓝 x)) :
    ∃ θ : ℝ, 0 < θ ∧
      UpperRate (speed p) (layerMoment p k (1+θ)) ((1+θ)*rate γ x) := by
  obtain ⟨q,hq,hu,ha⟩ := below_order hg hx hsub
  refine ⟨q-1, sub_pos.mpr hq, ?_⟩
  rw [show 1+(q-1)=q by ring, ← restricted_univ p k hq]
  apply H.moment p k x h hx hk q hq hu Set.univ isClosed_univ
  intro z hz _
  rw [← (endpoints γ x (zero_lt_one.trans hq)).1]
  exact ha.antitoneOn ⟨le_rfl, hx.le⟩ hz hz.1

theorem CountInputs.tilt_witness (H : CountInputs γ)
    (hg : 0 ≤ γ) (h : Regime p) (hy : 0 < y) (ha : 0 < α)
    (hsub : γ*y^2 < α)
    (hj : Tendsto (fun n => (j n : ℝ) / scale p n) atTop (𝓝 y))
    {b : ℝ} (hb : b < α*y - γ*y^3) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ n in atTop, exp (-(δ*speed p n)) ≤ prob (grid n) (tilt p α n)
      (fun R => exp (b * speed p n) ≤ (Z R (j n) : ℝ)) := by
  have h' := h.tilt_valid ha
  have hj' := h.tilt_layer ha hj
  have hy' := div_pos hy (Real.sqrt_pos.mpr ha)
  have hM := (H.mean _ _ _ h' hy' hj').1
  obtain ⟨θ, ht, hf⟩ := H.below_moment hg h' hy' (threshold_change ha hsub) hj'
  have hc := mul_pos ha (Real.sqrt_pos.mpr ha)
  have h₁ := hM.change_speed hc (h.tilt_speed ha)
  have h₂ := hf.change_speed hc (h.tilt_speed ha)
  rw [rescale_rate _ _ ha] at h₁
  rw [mul_assoc (1+θ), rescale_rate _ _ ha] at h₂
  exact moment_witness h.speed_top h'.prob ht hb h₁ h₂ δ hd

/-- Superexponential lower deviations. The only analytic hypotheses are
explicitly grouped in CountInputs, used in the thinner environment. -/
theorem CountInputs.lower_deviation (H : CountInputs γ)
    (hg : 0 ≤ γ) (h : Regime p) (hx : 0 < x) (hsub : γ*x^2 < 1)
    (hk : Tendsto (fun n => (k n : ℝ) / scale p n) atTop (𝓝 x))
    {b : ℝ} (hb : b < rate γ x) (K : ℝ) :
    ∀ᶠ n in atTop,
      prob (grid n) (p n) (fun R => (Z R (k n) : ℝ) < exp (b * speed p n)) <
        exp (-(K * speed p n)) := by
  obtain ⟨y, α, hy, ha, hu, hsub', hgap⟩ := nearby_parameters hsub hb
  obtain ⟨a,h₁,h₂⟩ := exists_between hgap
  have hj := h.round_layer (hx.trans hy)
  have hsep : ∀ᶠ n in atTop,
      exp (2*((1-α)/2*depth p n)) * tilt p α n ≤ p n := by
    filter_upwards with n
    unfold tilt
    rw [mul_left_comm, ← exp_add, show 2*((1-α)/2*depth p n)+(α-1)*depth p n = 0
      by ring, exp_zero, mul_one]
  have hw := H.tilt_witness hg h (hx.trans hy) ha hsub' hj h₂
  exact transfer_counts h.scale_top h.grows hj hk hy (by linarith : 0 < (1-α)/2)
    (h.tilt_valid ha).prob h.prob hsep h.size_cap h.mean_over_speed h₁ hw K

end
end RandomGrid
