import ShortJoint
import GridRankMean

/-! Uniform conditional Poisson comparison given the original optimum, Bernoulli model. -/
namespace Conditioning.Square
open Finset Real Filter Topology RandomGrid RandomGrid.Scan Decouple Stein
noncomputable section
open scoped Classical
variable {n : ℕ} {p c C d μ : ℝ} {x y : Point n}

theorem uniform_joint_error (hc : 0 < c) (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ d ∈ Set.Icc c C, ∀ U : Regions n, U.Pairwise Disjoint →
      ∀ h : ℕ → List ℕ → ℝ, (∀ i l, |h i l| ≤ 1) →
        |vectorGap (d/n) U M h| ≤ 5*((U.length+1:ℝ)*steinRate n c C) + ε := by
  by_cases hb : c ≤ C
  case neg => exact Eventually.of_forall fun _ _ hd => False.elim (hb (hd.1.trans hd.2))
  have hC := hc.trans_le hb
  let δ := min 1 (ε/62)
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  obtain ⟨K,hK,hA⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((lift_unbounded hc C).eventually_ge_atTop ((1+1/δ)/δ^2))).exists
  let k : ℝ := ↑(K^2)
  have hk : 0 < k := by unfold k; positivity
  let t := 3*k*C^2/δ
  have ht : 0 < t := by unfold t; positivity
  have ht' : 3*k*C^2 ≤ t*δ := (div_le_iff₀ hδ).mp le_rfl
  have ha : Tendsto (fun n : ℕ => C/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop K,ha.eventually_lt_const hδ,
    ha.eventually_lt_const (by norm_num : (0:ℝ) < 1/2),
    (release_rate_zero (K^2) hc C).eventually_lt_const zero_lt_one,
    (var_rate_zero hc C).eventually_lt_const zero_lt_one,
    rank_uniform C (by positivity : 0 < δ/(C*k*t))] with n hn hp hu hv hV hR
  intro d hd U hs h hh
  have hn' := hK.trans_le hn
  have hd' := hc.trans_le hd.1
  have hq : 0 ≤ d/n := by positivity
  have hq' := div_le_div_of_nonneg_right hd.2 (Nat.cast_nonneg (α := ℝ) n)
  have hu' := hq'.trans hu.le
  have hr : d/n*k*rankMean (M (n := n)) (d/n)*t ≤ δ := by
    have h₀ : 0 ≤ rankMean (M (n := n)) (d/n) := by
      have hf := avg_mono hq (by linarith : d/n ≤ 1) (v := univ) (f := fun _ => 0)
        (g := fun s : Finset (Point n) => (M s:ℝ)) (fun _ _ => Nat.cast_nonneg _)
      rwa [avg_const] at hf
    have hr' := (lt_div_iff₀ (by positivity : 0 < C*k*t)).mp (hR _ hq hq' (by linarith))
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hq' hk.le) h₀) ht.le) ?_
    convert hr'.le using 1
    ring
  have hs' := extend_regions hs
  have hx := short_partition K hK hn hc hd.1 hd.2 hu' hδ (min_le_left ..)
    (hq'.trans hp.le) hA hv.le hV.le ht ht' hr hs'.1 hs'.2
    (h := fun i l => h i l.tail) (fun _ _ => hh _ _)
  rw [extend_gap,List.length_cons,Nat.cast_add,Nat.cast_one] at hx
  exact hx.trans (add_le_add le_rfl (by linarith only [show δ ≤ ε/62 from min_le_right ..]))

theorem growing_joint (hc : 0 < c) (C : ℝ) (s : ℕ → ℕ)
    (hs : Tendsto (fun n => (s n:ℝ)*steinRate n c C) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ d ∈ Set.Icc c C, ∀ U : Regions n, U.Pairwise Disjoint →
      U.length ≤ s n → ∀ h : ℕ → List ℕ → ℝ, (∀ i l, |h i l| ≤ 1) →
        |vectorGap (d/n) U M h| < ε := by
  have ht := hs.add (stein_rate_zero hc C)
  rw [add_zero] at ht
  filter_upwards [uniform_joint_error hc C (by positivity : 0 < ε/2),
    ht.eventually_lt_const (by positivity : 0 < ε/10)] with n hn hx
  intro d hd U hu hl h hh
  have hb := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl)
    (by unfold steinRate; positivity : 0 ≤ steinRate n c C)
  exact (hn d hd U hu h hh).trans_lt (by linarith only [hb,hx])

theorem uniform_joint (hc : 0 < c) (C : ℝ) (s : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ d ∈ Set.Icc c C, ∀ U : Regions n, U.Pairwise Disjoint →
      U.length ≤ s → ∀ h : ℕ → List ℕ → ℝ, (∀ i l, |h i l| ≤ 1) →
        |vectorGap (d/n) U M h| < ε := by
  have ht := (stein_rate_zero hc C).const_mul (s:ℝ)
  rw [mul_zero] at ht
  exact growing_joint hc C (fun _ => s) ht he

end
end Conditioning.Square
