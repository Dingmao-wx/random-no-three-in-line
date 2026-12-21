import RandomGrid.UpperTail
import RandomGrid.Moments

/-! The moment part of Theorem 2 in the independent model, reduced
to the two analytic inputs. Order zero means the hit indicator. -/
namespace RandomGrid
open Finset Real Filter Topology Coupling
noncomputable section

def countMoment (p : ℕ → ℝ) (k : ℕ → ℕ) (q : ℝ) (n : ℕ) :=
  ∑ R ∈ (grid n).powerset, bern (grid n) (p n) R * momentValue (Z R (k n)) q

theorem countMoment_pos_order (p : ℕ → ℝ) (k : ℕ → ℕ) {q : ℝ} (hq : 0 < q) :
    countMoment p k q = layerMoment p k q := by
  funext n
  simp only [layerMoment, countMoment, momentValue_pos _ hq]

theorem countMoment_zero (p : ℕ → ℝ) (k : ℕ → ℕ) :
    countMoment p k 0 = tailProb p k := by
  funext n
  unfold countMoment tailProb hitProb
  exact sum_congr rfl fun R _ => by rw [hit_moment]

variable {p : ℕ → ℝ} {k : ℕ → ℕ} {γ x q : ℝ}

theorem moment_sandwich (h : Regime p) (k : ℕ → ℕ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    ∀ᶠ n in atTop, tailProb p k n ≤ countMoment p k q n ∧
      countMoment p k q n ≤ min ((layerMoment p k 1 n)^q) (layerMoment p k 1 n) := by
  filter_upwards [h.valid] with n hp
  rw [← countMoment_zero]
  simpa only [countMoment, layerMoment, Real.rpow_one] using
    small_moments (grid n).powerset (bern (grid n) (p n)) (fun R => Z R (k n))
      (fun R _ => bern_nonneg hp.1.le hp.2 _ R) (bern_sum _ _) h0 h1

theorem lower_from_typical (h : Regime p)
    (k : ℕ → ℕ) (h0 : 0 ≤ q) (b : ℝ) :
    ∀ᶠ n in atTop,
      prob (grid n) (p n) (fun R => exp (b * speed p n) ≤ (Z R (k n) : ℝ)) *
        exp (q * b * speed p n) ≤ countMoment p k q n := by
  filter_upwards [h.valid] with n hp
  rw [prob_bern, sum_mul, sum_filter]
  apply sum_le_sum
  intro R _
  have hnn := bern_nonneg hp.1.le hp.2 (grid n) R
  split
  next hz =>
    have hz' : Z R (k n) ≠ 0 := by
      have hh := (exp_pos _).trans_le hz
      exact Nat.ne_of_gt (by exact_mod_cast hh)
    apply mul_le_mul_of_nonneg_left _ hnn
    rw [momentValue, if_neg hz', show q * b * speed p n = b * speed p n * q by ring, exp_mul]
    exact Real.rpow_le_rpow (exp_pos _).le hz h0
  next =>
    apply mul_nonneg hnn
    unfold momentValue
    split
    · exact le_rfl
    · positivity

theorem CountInputs.small_rate (H : CountInputs γ)
    (hg : 0 ≤ γ) (h : Regime p) (hx : 0 < x)
    (hk : Tendsto (fun n => (k n : ℝ) / scale p n) atTop (𝓝 x))
    (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    ExactRate (speed p) (countMoment p k q) (min (q * rate γ x) (rate γ x)) := by
  have hS := moment_sandwich h k h0 h1
  constructor
  · rcases lt_or_ge (γ*x^2) 1 with hsub | hcrit
    · intro ε hε
      have hhalf := H.typical_half hg h hx hsub hk
        (show rate γ x - ε/2 < rate γ x by linarith)
      have hv := (h.speed_top.const_mul_atTop (show 0 < ε/2 by positivity)).eventually_ge_atTop 1
      filter_upwards [hhalf, hv, h.speed_top.eventually_gt_atTop 0,
        lower_from_typical h k h0 (rate γ x - ε/2)] with n hn he hvn hl
      refine le_trans ?_ hl
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ((exp_neg_le_half he).trans hn) (exp_pos _).le)
      rw [← exp_add, exp_le_exp, ← neg_mul, ← add_mul]
      exact mul_le_mul_of_nonneg_right
        (by linarith [min_le_left (q * rate γ x) (rate γ x),
          mul_le_mul_of_nonneg_right h1 hε.le]) hvn.le
    · intro ε hε
      filter_upwards [(H.tail_rate hg h hx hcrit hk).1 ε hε, hS,
        h.speed_top.eventually_gt_atTop 0] with n hn hs hv
      exact le_trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (sub_le_sub (min_le_right _ _) le_rfl) hv.le)) (hn.trans hs.1)
  · intro ε hε
    filter_upwards [(H.mean p k x h hx hk).2 ε hε, hS, h.valid,
      h.speed_top.eventually_gt_atTop 0] with n hn hs hp hv
    apply le_trans hs.2
    rcases le_total (q * rate γ x) (rate γ x) with hq | hq
    · rw [min_eq_left hq]
      refine (min_le_left _ _).trans ?_
      have hnn : 0 ≤ layerMoment p k 1 n := by
        apply sum_nonneg
        intro R _
        exact mul_nonneg (bern_nonneg hp.1.le hp.2 _ _) (by positivity)
      refine (Real.rpow_le_rpow hnn hn h0).trans ?_
      rw [← Real.exp_mul, exp_le_exp, mul_right_comm]
      exact mul_le_mul_of_nonneg_right
        (by linarith [mul_le_mul_of_nonneg_right h1 hε.le]) hv.le
    · rw [min_eq_right hq]
      exact (min_le_right _ _).trans hn

theorem CountInputs.large_rate (H : CountInputs γ)
    (hg : 0 ≤ γ) (h : Regime p) (hx : 0 < x)
    (hk : Tendsto (fun n => (k n : ℝ) / scale p n) atTop (𝓝 x))
    (hcrit : γ*x^2 ≠ 1) :
    ∀ᶠ q in 𝓝[>] (1:ℝ),
      ExactRate (speed p) (countMoment p k q) (max (q * rate γ x) (rate γ x)) := by
  have monotone : ∀ᶠ q in 𝓝[>] (1:ℝ), StrictAntiOn (Phi γ x q) (Set.Icc 0 x) ∨
      StrictMonoOn (Phi γ x q) (Set.Icc 0 x) := by
    rcases lt_or_gt_of_ne hcrit with hs | hs
    · exact (phase_below hg hx.le hs).mono fun _ hq => Or.inl hq
    · exact (phase_above hg hx.le hs).mono fun _ hq => Or.inr hq
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (show (1:ℝ)<2 by norm_num)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 1)), monotone] with q hq hu hm
  have hq' : 1 < q := hq
  have hpos := zero_lt_one.trans hq'
  constructor
  · intro ε hε
    have he := div_pos hε hpos
    filter_upwards [(H.mean p k x h hx hk).1 ε hε,
      (H.mean p k x h hx hk).1 _ he, h.valid] with n h₁ h₂ hp
    have hlow : max ((layerMoment p k 1 n)^q) (layerMoment p k 1 n) ≤ countMoment p k q n := by
      simpa only [countMoment, layerMoment, Real.rpow_one] using
        large_moments (grid n).powerset (bern (grid n) (p n)) (fun R => Z R (k n))
          (fun R _ => bern_nonneg hp.1.le hp.2 _ R) (bern_sum _ _) hq'.le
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
  · rw [countMoment_pos_order p k hpos, ← restricted_univ p k hq']
    apply H.moment p k x h hx hk q hq' hu.le Set.univ isClosed_univ
    intro z hz _
    rcases hm with hm|hm
    · apply le_trans (hm.antitoneOn ⟨le_rfl,hx.le⟩ hz hz.1)
      rw [(endpoints γ x hpos).1]
      exact le_max_left _ _
    · apply le_trans (hm.monotoneOn hz ⟨hx.le,le_rfl⟩ hz.2)
      rw [(endpoints γ x hpos).2]
      exact le_max_right _ _

end
end RandomGrid
