import RandomGrid.FiniteCorrection

/-! On the scale v, sampling without replacement gives the same mean rate. -/
namespace RandomGrid
open Finset Real Filter Topology Coupling
noncomputable section

variable {p : ℕ → ℝ} {b k : ℕ → ℕ} {x γ : ℝ}

theorem layer_over_speed (h : Regime p)
    (hk : Tendsto (fun n => (k n : ℝ) / scale p n) atTop (𝓝 x)) :
    Tendsto (fun n => (k n:ℝ)/speed p n) atTop (𝓝 0) := by
  simpa only [speed,div_mul_eq_div_div] using hk.div_atTop h.grows

theorem FixedSize.size_top (hf : FixedSize p b) (h : Regime p) :
    Tendsto (fun n => (b n:ℝ) / speed p n) atTop atTop := by
  refine h.mean_over_speed.congr' ?_
  filter_upwards [hf] with n hn
  have hN : (0:ℝ) < (grid n).card := by exact_mod_cast hn.1.trans_le hn.2.1
  rw [hn.2.2,mul_div_cancel₀ _ hN.ne']

theorem FixedSize.layer_small (hf : FixedSize p b) (h : Regime p)
    (hk : Tendsto (fun n => (k n : ℝ) / scale p n) atTop (𝓝 x)) :
    ∀ᶠ n in atTop, 2*k n ≤ b n := by
  have hl := (layer_over_speed h hk).const_mul 2
  rw [mul_zero] at hl
  filter_upwards [hl.eventually_lt_const zero_lt_one,(hf.size_top h).eventually_ge_atTop 1,
    h.speed_top.eventually_gt_atTop 0] with n hn hb hv
  rw [← mul_div_assoc] at hn
  have hh := (div_le_div_iff_of_pos_right hv).mp (hn.le.trans hb)
  exact_mod_cast hh

def fixedMean (b k : ℕ → ℕ) (n : ℕ) :=
  ∑ W ∈ (grid n).powersetCard (b n), fixed (grid n) (b n) W * (Z W (k n) : ℝ)

theorem FixedSize.mean_bounds (hf : FixedSize p b) (h : Regime p)
    (hk : Tendsto (fun n => (k n : ℝ) / scale p n) atTop (𝓝 x)) :
    ∀ᶠ n in atTop, weightedCount p k n * exp (-(k n:ℝ)) ≤ fixedMean b k n ∧
      fixedMean b k n ≤ weightedCount p k n := by
  filter_upwards [hf,hf.layer_small h hk] with n hn hkn
  obtain ⟨hl,hu⟩ := finite_correction hn.2.1 hn.1 hkn
  have hd : 2*(k n:ℝ)^2 / b n ≤ k n := by
    have hb : (0:ℝ) < b n := by exact_mod_cast hn.1
    have hh : 2*(k n:ℝ) ≤ b n := by exact_mod_cast hkn
    rw [div_le_iff₀ hb]
    nlinarith [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (k n) : (0:ℝ) ≤ k n)]
  unfold fixedMean weightedCount grid
  rw [fixed_first n (k n) (b n) hn.2.1 (by omega),hn.2.2,mul_assoc]
  refine ⟨mul_le_mul_of_nonneg_left (le_trans ?_ hl) (Nat.cast_nonneg _),
    mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)⟩
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hd)) (by positivity)

theorem CountInputs.fixed_mean (H : CountInputs γ) (hf : FixedSize p b)
    (h : Regime p) (hx : 0 < x)
    (hk : Tendsto (fun n => (k n : ℝ) / scale p n) atTop (𝓝 x)) :
    ExactRate (speed p) (fixedMean b k) (rate γ x) := by
  have hm := H.mean p k x h hx hk
  rw [mean_eq_weighted] at hm
  have hc := hf.mean_bounds h hk
  constructor
  · intro ε he
    have hd : 0 < ε/2 := by positivity
    filter_upwards [hc,hm.1 _ hd,(layer_over_speed h hk).eventually_lt_const hd,
      h.speed_top.eventually_gt_atTop 0] with n hn hh hk' hv
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans hn.1)
    rw [← exp_add,exp_le_exp]
    linarith [(div_lt_iff₀ hv).mp hk']
  · intro ε he
    filter_upwards [hc,hm.2 ε he] with n hn hh using hn.2.trans hh

end
end RandomGrid
