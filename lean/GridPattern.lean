import PatternLimit
import CriticalPoisson

/-! Full Bernoulli pattern approximation from the summed absolute joint defects. -/
namespace Conditioning.Square
open Finset Real Filter Topology RandomGrid
noncomputable section
open scoped Classical
variable {n : ℕ} {d : ℕ → ℝ} {v c : ℝ}
open Pattern Factorial Decouple RandomGrid.Scan
variable {p C μ : ℝ}


def gridJoint (n : ℕ) (p : ℝ) := inclusion (bernWeight univ p) (iso (triples n))

theorem grid_joint (A : Finset (Point n)) (p : ℝ) : gridJoint n p A = jointMass A p := by
  rw [jointMass,prob_sum]
  rfl

theorem site_mem (hp : 0 < p) (hu : p ≤ 1/2) (x : Point n) :
    siteProb p x ∈ Set.Icc (0:ℝ) 1 := by
  have hq : 0 ≤ 1-p := by linarith
  refine ⟨(siteProb_pos x hp hu).le,?_⟩
  rw [← joint_single,jointMass,prob_sum,← bern_total (α := Point n) p]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => by unfold bernWeight; positivity)

theorem grid_defect {a : ℝ} (k : ℕ) (hn : 0 < n)
    (hc : 0 < c) (hd : c ≤ a) (hC : a ≤ C) (hu : a/n ≤ 1/2) :
    ((k+1).factorial:ℝ) * discrepancy (gridJoint n (a/n)) (weight (siteProb (a/n))) (k+1) ≤
      momentRate k n c C * gridExpectation n a ^ k := by
  have hp := hc.trans_le hd
  have hb := hp.trans_le hC
  have hs : 0 < scaleBound C := Real.exp_pos _
  have hm : 0 ≤ peakSite n c C := by unfold peakSite; positivity
  have he : a/n*(n:ℝ) ≤ C := by rw [div_mul_cancel₀ _ (by positivity)]; exact hC
  have ht : 0 < a/n := by positivity
  have hq (x : Point n) := (siteProb_pos x ht hu).le
  have hw (x : Point n) := site_bound x hc hd hC hu
  have hl := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  have hr : 0 ≤ errorRow n (a/n) := by unfold errorRow rowBound; positivity
  let V := (univ : Finset (Point n))
  let D := peakSite n c C * ((k:ℝ)^2*n + momentCost k C * (k * errorRow n (a/n)))
  have hD : 0 ≤ D := by unfold D momentCost; positivity
  have hd' : discrepancy (gridJoint n (a/n)) (weight (siteProb (a/n))) (k+1) ≤
      ∑ I ∈ V.powersetCard (k+1), weight (siteProb (a/n)) I *
        ∑ x ∈ I, charge (a/n) k C (I.erase x) x := by
    apply sum_le_sum
    intro I hi
    rw [grid_joint]
    exact joint_defect (mem_powersetCard.mp hi).2 ht hu he
  rw [peel_weight V _ k (charge (a/n) k C)] at hd'
  have he' := hd'.trans (sum_le_sum fun U hU =>
    mul_le_mul_of_nonneg_left (charge_row V U (mem_powersetCard.mp hU).2 ht.le hb.le hm hw)
      (weight_nn hq U))
  rw [← sum_mul] at he'
  refine (mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg _)).trans ?_
  have ha : ((k:ℝ)+1)*D ≤ momentRate k n c C :=
    (le_add_of_nonneg_right (mul_nonneg (sq_nonneg (k:ℝ)) hm)).trans
      (moment_rate_bound k hn hc hd hC)
  rw [gridExpectation,region_mean,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have ht' := mul_le_mul ha (distinct_le V hq k) (distinct_nn hq V k)
    ((by positivity : 0 ≤ ((k:ℝ)+1)*D).trans ha)
  refine le_trans ?_ ht'
  unfold distinct D
  apply le_of_eq; ring

theorem grid_layers (hc : 0 < c) (hd : ∀ᶠ n in atTop, d n ∈ Set.Icc c C)
    (hm : Tendsto (fun n => gridExpectation n (d n)) atTop (𝓝 μ)) (k : ℕ) :
    Tendsto (fun n => layer (gridJoint n (d n/n)) k) atTop (𝓝 (μ^k / k.factorial)) := by
  have h := (regional_moments hc hd (fun _ => univ) hm k).div_const (k.factorial:ℝ)
  refine h.congr' (Eventually.of_forall fun n => ?_)
  rw [moment_expansion,mul_div_cancel_left₀ _ (by positivity)]
  exact sum_congr rfl fun A _ => (grid_joint A _).symm

theorem grid_discrepancy (hc : 0 < c) (hd : ∀ᶠ n in atTop, d n ∈ Set.Icc c C)
    (hm : Tendsto (fun n => gridExpectation n (d n)) atTop (𝓝 μ)) (k : ℕ) :
    Tendsto (fun n => discrepancy (gridJoint n (d n/n)) (weight (siteProb (d n/n))) k)
      atTop (𝓝 0) := by
  cases k with
  | zero =>
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
    have h : gridJoint n (d n/n) ∅ = 1 := by
      rw [gridJoint,inclusion,sum_filter]
      simp only [empty_subset,if_true,bern_total]
    simp [discrepancy,Pattern.layer,h,weight]
  | succ k =>
    have ht := ((moment_rate_zero k hc C).mul (hm.pow k)).div_const ((k+1).factorial:ℝ)
    rw [zero_mul,zero_div] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ => sum_nonneg fun _ _ => abs_nonneg _) ?_
    have hu : Tendsto (fun n : ℕ => C/n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [eventually_gt_atTop 0,hd,hu.eventually_lt_const
      (show (0:ℝ) < 1/2 by norm_num)] with n hn ha hh
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact grid_defect k hn hc ha.1 ha.2
      ((div_le_div_of_nonneg_right ha.2 (by positivity)).trans hh.le)

theorem site_eventual (hc : 0 < c) (hd : ∀ᶠ n in atTop, d n ∈ Set.Icc c C) :
    ∀ᶠ n in atTop, ∀ x : Point n, siteProb (d n/n) x ∈ Set.Icc (0:ℝ) 1 := by
  have hu : Tendsto (fun n : ℕ => C/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,hd,hu.eventually_lt_const
    (show (0:ℝ) < 1/2 by norm_num)] with n hn ha hh x
  have hp := hc.trans_le ha.1
  exact site_mem (by positivity) ((div_le_div_of_nonneg_right ha.2 (by positivity)).trans hh.le) x

theorem independent_test_limit (hc : 0 < c) (hd : ∀ᶠ n in atTop, d n ∈ Set.Icc c C)
    (hm : Tendsto (fun n => gridExpectation n (d n)) atTop (𝓝 μ))
    (g : ∀ n, Finset (Point n) → ℝ) (hg : ∀ n A, |g n A| ≤ 1) :
    Tendsto (fun n => evaluate (bernWeight univ (d n/n)) (iso (triples n)) (g n) -
      evaluate (fieldWeight (siteProb (d n/n))) id (g n)) atTop (𝓝 0) := by
  refine test_limit ?_ ?_ (grid_layers hc hd hm) ?_ g hg
  · exact (weights_eventual hc hd).mono fun n hn s => hn s (mem_powerset.mpr (subset_univ _))
  · exact (site_eventual hc hd).mono fun n hn => field_nn hn
  · simp_rw [field_inclusion]
    exact grid_discrepancy hc hd hm

theorem bernoulli_pattern_tv (hc : 0 < c) (hd : ∀ᶠ n in atTop, d n ∈ Set.Icc c C)
    (hm : Tendsto (fun n => gridExpectation n (d n)) atTop (𝓝 μ)) :
    Tendsto (fun n => Pattern.distance (bernWeight univ (d n/n)) (iso (triples n))
      (fieldWeight (siteProb (d n/n))) id) atTop (𝓝 0) :=
  distance_limit (independent_test_limit hc hd hm)

theorem critical_pattern_tv (hd : ∀ᶠ n in atTop, 0 ≤ d n)
    (hv : Tendsto (fun n => windowCoord n (d n)) atTop (𝓝 v)) :
    Tendsto (fun n => Pattern.distance (bernWeight univ (d n/n)) (iso (triples n))
      (fieldWeight (siteProb (d n/n))) id) atTop (𝓝 0) :=
  bernoulli_pattern_tv (half_pos critical_pos) (window_compact hd hv) (critical_mean hd hv)

end
end Conditioning.Square
