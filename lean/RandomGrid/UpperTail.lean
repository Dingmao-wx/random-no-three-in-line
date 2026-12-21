import RandomGrid.CountReduction
import RandomGrid.Thinning

/-! Upper tails and the threshold case of Theorem 1 for independent grids,
conditional only on the counting estimates in CountInputs. -/
namespace RandomGrid
open Real Finset Filter Topology Coupling
noncomputable section

theorem ExactRate.log_limit {v F : ℕ → ℝ} {r : ℝ} (h : ExactRate v F r)
    (hv : Tendsto v atTop atTop) :
    (∀ᶠ n in atTop, 0 < F n) ∧
    Tendsto (fun n => log (F n) / v n) atTop (𝓝 r) := by
  have hp : ∀ᶠ n in atTop, 0 < F n := by
    filter_upwards [h.1 1 zero_lt_one] with n hn using (exp_pos _).trans_le hn
  refine ⟨hp, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  have he : 0 < ε/2 := by positivity
  filter_upwards [hv.eventually_gt_atTop 0, h.1 _ he, h.2 _ he, hp] with n hn hl hu hfn
  have h₁ := log_le_log (exp_pos _) hl
  have h₂ := log_le_log hfn hu
  rw [log_exp] at h₁ h₂
  rw [Real.dist_eq, abs_lt]
  have hlo := (le_div_iff₀ hn).mpr h₁
  have hhi := (div_le_iff₀ hn).mpr h₂
  constructor <;> linarith

theorem exp_neg_le_half {v : ℝ} (hv : 1 ≤ v) : exp (-v) ≤ 1/2 := by
  rw [exp_neg, one_div, inv_le_inv₀ (exp_pos _) (by norm_num : (0:ℝ)<2)]
  linarith [Real.add_one_le_exp v]

theorem prob_ge_complement {V : Type*} [DecidableEq V] (S : Finset V)
    (p : ℝ) (z : Finset V → ℝ) (t : ℝ) :
    prob S p (fun R => t ≤ z R) + prob S p (fun R => z R < t) = 1 := by
  rw [prob_bern, prob_bern, sum_filter, sum_filter, ← sum_add_distrib, ← bern_sum S p]
  apply sum_congr rfl
  intro R _
  rcases le_or_gt t (z R) with h|h
  · simp [h, not_lt.mpr h]
  · simp [h, not_le.mpr h]

theorem hit_as_prob {n : ℕ} (p : ℝ) (k : ℕ) :
    hitProb (grid n) p k = prob (grid n) p (fun R => 1 ≤ (Z R k : ℝ)) := by
  rw [prob_bern, sum_filter]
  unfold hitProb
  apply sum_congr rfl
  intro R _
  have h : (1 : ℝ) ≤ Z R k ↔ k ≤ M R := by
    rw [← hit_iff]
    exact_mod_cast (show 1 ≤ Z R k ↔ 0 < Z R k by omega)
  simp [h]

def tailProb (p : ℕ → ℝ) (k : ℕ → ℕ) (n : ℕ) := hitProb (grid n) (p n) (k n)

variable {γ x : ℝ} {p : ℕ → ℝ} {k : ℕ → ℕ}

theorem CountInputs.typical_half (H : CountInputs γ)
    (hg : 0 ≤ γ) (h : Regime p) (hx : 0 < x) (hsub : γ*x^2 < 1)
    (hk : Tendsto (fun n => (k n : ℝ) / scale p n) atTop (𝓝 x))
    {b : ℝ} (hb : b < rate γ x) :
    ∀ᶠ n in atTop, 1/2 ≤ prob (grid n) (p n)
      (fun R => exp (b * speed p n) ≤ (Z R (k n) : ℝ)) := by
  filter_upwards [H.lower_deviation hg h hx hsub hk hb 1,
    h.speed_top.eventually_ge_atTop 1] with n hn hv
  rw [one_mul] at hn
  have he := prob_ge_complement (grid n) (p n) (fun R => (Z R (k n) : ℝ)) (exp (b*speed p n))
  linarith [exp_neg_le_half hv]

theorem CountInputs.hit_half (H : CountInputs γ)
    (hg : 0 ≤ γ) (h : Regime p) (hx : 0 < x) (hsub : γ*x^2 < 1)
    (hk : Tendsto (fun n => (k n : ℝ) / scale p n) atTop (𝓝 x)) :
    ∀ᶠ n in atTop, 1/2 ≤ tailProb p k n := by
  have hr : 0 < rate γ x := by unfold rate; nlinarith [mul_lt_mul_of_pos_right hsub hx]
  simpa only [tailProb, hit_as_prob, zero_mul, exp_zero] using H.typical_half hg h hx hsub hk hr

theorem thinning_cost {α ε : ℝ} (ha : 1 < α) (h : Regime p)
    (hk : Tendsto (fun n => (k n : ℝ) / scale p n) atTop (𝓝 x))
    (he : rate γ x - ε/2 < -(α-1)*x) (hε : 0 < ε)
    (hh : ∀ᶠ n in atTop, 1/2 ≤ tailProb (tilt p α) k n) :
    ∀ᶠ n in atTop, exp ((rate γ x-ε)*speed p n) ≤ tailProb p k n := by
  have ha' := zero_lt_one.trans ha
  have hv := (h.speed_top.const_mul_atTop (show 0 < ε/2 by positivity)).eventually_ge_atTop 1
  filter_upwards [(h.tilt_valid ha').valid, hh, hv, h.grows.eventually_gt_atTop 0,
    h.scale_top.eventually_gt_atTop 0, (hk.const_mul (-(α-1))).eventually_const_lt he]
    with n hp ht hv' hd hm hr
  let u := exp (-((α-1)*depth p n))
  have hu : u ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by linarith) hd.le))
  have hl := thinning_lower (grid n) (k n) hp.1.le hp.2 (show 0 ≤ u from (exp_pos _).le) hu
  have hid : tilt p α n * u = p n := by
    unfold tilt u
    rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
  rw [hid] at hl
  have hb : rate γ x - ε/2 < -(α-1)*((k n : ℝ)/scale p n) := hr
  rw [← mul_div_assoc, lt_div_iff₀ hm] at hb
  have hc : exp ((rate γ x - ε/2)*speed p n) ≤ u^(k n) := by
    unfold u speed
    rw [← exp_nat_mul, exp_le_exp]
    linarith [mul_lt_mul_of_pos_right hb hd]
  calc
    _ = exp (-(ε/2*speed p n)) * exp ((rate γ x - ε/2)*speed p n) := by
      rw [← exp_add]; congr 1; ring
    _ ≤ tailProb (tilt p α) k n * u^(k n) :=
      mul_le_mul ((exp_neg_le_half hv').trans ht) hc (exp_pos _).le
        ((by norm_num : (0:ℝ) ≤ 1/2).trans ht)
    _ ≤ _ := hl

theorem CountInputs.tail_rate (H : CountInputs γ)
    (hg : 0 ≤ γ) (h : Regime p) (hx : 0 < x) (hcrit : 1 ≤ γ*x^2)
    (hk : Tendsto (fun n => (k n : ℝ) / scale p n) atTop (𝓝 x)) :
    ExactRate (speed p) (tailProb p k) (rate γ x) := by
  constructor
  · intro ε hε
    let α := γ*x^2 + ε/(4*x)
    have hs : γ*x^2 < α := lt_add_of_pos_right _ (by positivity)
    have ha := hcrit.trans_lt hs
    have ha' := zero_lt_one.trans ha
    have he : rate γ x - ε/2 < -(α-1)*x := by
      unfold rate α
      linarith [div_mul_cancel₀ ε (show 4*x ≠ 0 by positivity)]
    exact thinning_cost ha h hk he hε
      (H.hit_half hg (h.tilt_valid ha') (div_pos hx (sqrt_pos.mpr ha'))
        (threshold_change ha' hs) (h.tilt_layer ha' hk))
  · intro ε hε
    filter_upwards [(H.mean p k x h hx hk).2 ε hε, h.valid] with n hn hp
    refine le_trans ?_ hn
    unfold tailProb hitProb layerMoment
    apply sum_le_sum
    intro R _
    apply mul_le_mul_of_nonneg_left _ (bern_nonneg hp.1.le hp.2 _ _)
    rw [Real.rpow_one]
    split
    next hm =>
      have hz := (hit_iff R (k n)).mpr hm
      exact_mod_cast (show 1 ≤ Z R (k n) by omega)
    next => exact Nat.cast_nonneg _

theorem CountInputs.tail_log_limit (H : CountInputs γ)
    (hg : 0 ≤ γ) (h : Regime p) (hx : 0 < x) (hcrit : 1 ≤ γ*x^2)
    (hk : Tendsto (fun n => (k n : ℝ) / scale p n) atTop (𝓝 x)) :
    (∀ᶠ n in atTop, 0 < tailProb p k n) ∧
    Tendsto (fun n => log (tailProb p k n) / speed p n) atTop (𝓝 (rate γ x)) :=
  (H.tail_rate hg h hx hcrit hk).log_limit h.speed_top

end
end RandomGrid
