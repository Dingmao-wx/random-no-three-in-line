import RandomGrid.FixedTail

/-! All moment rates in the fixed-size model. -/
namespace RandomGrid
open Finset Real Filter Topology Coupling
noncomputable section
variable {p : ℕ → ℝ} {b k : ℕ → ℕ} {γ x q a : ℝ}

theorem FixedSize.moment_upper (hf : FixedSize p b) (h : Regime p)
    (hu : UpperRate (speed p) (countMoment p k q) a) :
    UpperRate (speed p) (fixedMoment b k q) a :=
  hf.avg_upper h (F := fun n W => momentValue (Z W (k n)) q) (fun _ _ => momentValue_nn _ _) hu

theorem CountInputs.fixed_half (H : CountInputs γ) (hg : 0 ≤ γ)
    (hf : FixedSize p b) (h : Regime p) (hx : 0 < x) (hs : γ*x^2 < 1)
    (hk : Tendsto (fun n => (k n : ℝ) / scale p n) atTop (𝓝 x))
    (ha : a < rate γ x) :
    ∀ᶠ n in atTop, 1/2 ≤ fixedProb (n := n) (b n)
      (fun W => exp (a*speed p n) ≤ (Z W (k n):ℝ)) := by
  filter_upwards [hf,H.fixed_lower hg hf h hx hs hk ha 1,h.speed_top.eventually_ge_atTop 1]
    with n hn hl hv
  rw [one_mul] at hl
  have hc : fixedProb (n := n) (b n) (fun W => exp (a*speed p n) ≤ (Z W (k n):ℝ)) +
      fixedProb (n := n) (b n) (fun W => (Z W (k n):ℝ) < exp (a*speed p n)) = 1 := by
    rw [fixedProb_sum,fixedProb_sum,← sum_add_distrib,← fixed_sum hn.2.1]
    apply sum_congr rfl
    intro W _
    rcases le_or_gt (exp (a*speed p n)) (Z W (k n):ℝ) with hh|hh
    · simp [hh,not_lt.mpr hh]
    · simp [hh,not_le.mpr hh]
  linarith [exp_neg_le_half hv]

theorem fixed_typical_bound (p : ℕ → ℝ) (b k : ℕ → ℕ) (h0 : 0 ≤ q) (a : ℝ) :
    ∀ᶠ n in atTop, fixedProb (n := n) (b n)
      (fun W => exp (a*speed p n) ≤ (Z W (k n):ℝ)) * exp (q*a*speed p n) ≤
      fixedMoment b k q n := by
  filter_upwards with n
  rw [fixedProb_sum,sum_mul]
  unfold fixedMoment fixedAvg
  apply sum_le_sum
  intro W _
  have hw : 0 ≤ fixed (grid n) (b n) W := by unfold fixed; positivity
  split
  next hz =>
    have hh := (exp_pos _).trans_le hz
    have hz' : Z W (k n) ≠ 0 := Nat.ne_of_gt (by exact_mod_cast hh)
    apply mul_le_mul_of_nonneg_left _ hw
    simp only [momentValue,if_neg hz']
    rw [show q*a*speed p n = a*speed p n*q by ring,exp_mul]
    exact Real.rpow_le_rpow (exp_pos _).le hz h0
  next =>
    rw [zero_mul]
    exact mul_nonneg hw (momentValue_nn _ _)

theorem CountInputs.fixed_small_rate (H : CountInputs γ)
    (hg : 0 ≤ γ) (hf : FixedSize p b) (h : Regime p) (hx : 0 < x)
    (hk : Tendsto (fun n => (k n : ℝ) / scale p n) atTop (𝓝 x))
    (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    ExactRate (speed p) (fixedMoment b k q) (min (q * rate γ x) (rate γ x)) := by
  have hS : ∀ᶠ n in atTop, fixedTail b k n ≤ fixedMoment b k q n := by
    rw [← fixedMoment_zero]
    filter_upwards [hf] with n hn
    exact (small_moments ((grid n).powersetCard (b n)) (fixed (grid n) (b n))
      (fun W => Z W (k n)) (fun _ _ => by unfold fixed; positivity)
      (fixed_sum hn.2.1) h0 h1).1
  constructor
  · rcases lt_or_ge (γ*x^2) 1 with hsub | hcrit
    · intro ε hε
      have hhalf := H.fixed_half hg hf h hx hsub hk
        (show rate γ x - ε/2 < rate γ x by linarith)
      have hv := (h.speed_top.const_mul_atTop (show 0 < ε/2 by positivity)).eventually_ge_atTop 1
      filter_upwards [hhalf, hv, h.speed_top.eventually_gt_atTop 0,
        fixed_typical_bound p b k h0 (rate γ x - ε/2)] with n hn he hvn hl
      refine le_trans ?_ hl
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ((exp_neg_le_half he).trans hn) (exp_pos _).le)
      rw [← exp_add, exp_le_exp, ← neg_mul, ← add_mul]
      exact mul_le_mul_of_nonneg_right
        (by linarith [min_le_left (q * rate γ x) (rate γ x),
          mul_le_mul_of_nonneg_right h1 hε.le]) hvn.le
    · intro ε hε
      filter_upwards [(H.fixed_tail_rate hg hf h hx hcrit hk).1 ε hε, hS,
        h.speed_top.eventually_gt_atTop 0] with n hn hs hv
      exact le_trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (sub_le_sub (min_le_right _ _) le_rfl) hv.le)) (hn.trans hs)
  · exact hf.moment_upper h (H.small_rate hg h hx hk h0 h1).2

theorem CountInputs.fixed_large_rate (H : CountInputs γ)
    (hg : 0 ≤ γ) (hf : FixedSize p b) (h : Regime p) (hx : 0 < x)
    (hk : Tendsto (fun n => (k n : ℝ) / scale p n) atTop (𝓝 x))
    (hcrit : γ*x^2 ≠ 1) :
    ∀ᶠ q in 𝓝[>] (1:ℝ),
      ExactRate (speed p) (fixedMoment b k q) (max (q * rate γ x) (rate γ x)) := by
  filter_upwards [self_mem_nhdsWithin,H.large_rate hg h hx hk hcrit] with q hq hr
  have hq' : 1 < q := hq
  have hpos := zero_lt_one.trans hq'
  constructor
  · intro ε hε
    have he := div_pos hε hpos
    filter_upwards [(H.fixed_mean hf h hx hk).1 ε hε,
      (H.fixed_mean hf h hx hk).1 _ he, hf] with n h₁ h₂ hp
    have hlow : max ((fixedMean b k n)^q) (fixedMean b k n) ≤ fixedMoment b k q n := by
      exact
        large_moments ((grid n).powersetCard (b n)) (fixed (grid n) (b n)) (fun R => Z R (k n))
          (fun _ _ => by unfold fixed; positivity) (fixed_sum hp.2.1) hq'.le
    refine le_trans ?_ hlow
    rcases le_total (q * rate γ x) (rate γ x) with hq₁|hq₁
    · rw [max_eq_right hq₁]
      exact h₁.trans (le_max_right _ _)
    · rw [max_eq_left hq₁]
      refine le_trans ?_ (le_max_left _ _)
      have hh := Real.rpow_le_rpow (exp_pos _).le h₂ hpos.le
      rw [← exp_mul, mul_right_comm, sub_mul, div_mul_cancel₀ _ hpos.ne',
          mul_comm (rate γ x) q] at hh
      exact hh
  · exact hf.moment_upper h hr.2

end
end RandomGrid
