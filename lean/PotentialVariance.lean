import PencilPotential
import Mathlib.Data.Fintype.Prod

/-! A variance-to-mean bound uniform in all deterministic regions. -/
namespace Conditioning.Square
open Finset Real Filter Topology RandomGrid RandomGrid.Scan Decouple Stein
noncomputable section
open scoped Classical
variable {n : ℕ} {p c C d μ : ℝ} {x y : Point n}

theorem region_positive {R : Finset (Point n)} (hr : R.Nonempty) (hp : 0 < p) (hu : p ≤ 1/2) :
    0 < regionMean R p := by
  rw [region_mean]
  exact sum_pos (fun x _ => siteProb_pos x hp hu) hr

theorem region_ceiling (R : Finset (Point n)) (hp : 0 ≤ p) (hu : p ≤ 1) :
    regionMean R p ≤ (n:ℝ)^2*p := by
  rw [← potential_mean,← avg_const p ((n:ℝ)^2*p) (univ : Finset (Point n))]
  refine avg_mono hp hu fun s _ => ?_
  have hb : (R.card:ℝ) ≤ (n:ℝ)^2 := by
    exact_mod_cast (show R.card ≤ n^2 by simpa [Point,Fintype.card_prod,pow_two] using
      (card_le_card (subset_univ R)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb hp)
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun x _ => mul_le_of_le_one_right hp ?_
  unfold eligible
  split <;> norm_num

theorem potential_finite (R : Finset (Point n)) (hp : 0 < p) (hu : p ≤ 1/2)
    (hc : p*n ≤ C) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ x : Point n, siteProb p x ≤ B) :
    potentialVar R p ≤ regionMean R p * (p + B * (1 + covCost C * errorRow n p)) := by
  have hC := (mul_nonneg hp.le (Nat.cast_nonneg (α := ℝ) n)).trans hc
  have hv (x : Point n) := (siteProb_pos x hp hu).le
  have he : regionMean R p = ∑ x ∈ R, siteProb p x := region_mean R p
  rw [potential_expand,he,sq,sum_mul_sum,← sum_sub_distrib,sum_mul]
  refine sum_le_sum fun x hx => ?_
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ y ∈ R, siteProb p x * ((if x = y then p else 0) + B * covWeight p C x y) := by
      refine sum_le_sum fun y _ => ?_
      refine (sub_le_iff_le_add'.mpr (potential_pair x y hp hu hc)).trans ?_
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (hb y) (cov_weight_nonneg hp.le hC x y))) (hv x)
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib,sum_ite_eq,if_pos hx,← mul_sum]
      refine mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left ?_ hB)) (hv x)
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ R)
        (fun _ _ _ => cov_weight_nonneg hp.le hC ..)).trans (cov_row x hp.le hC)

theorem potential_uniform (R : Finset (Point n)) (hn : 0 < n)
    (hc : 0 < c) (hd : c ≤ d) (hC : d ≤ C) (hu : d/n ≤ 1/2) :
    potentialVar R (d/n) ≤ regionMean R (d/n) * (d/n + varRate n c C) := by
  have hp := hc.trans_le hd
  have hdn : 0 < d/n := by positivity
  have hb := hp.trans_le hC
  have he : d/n*(n:ℝ) ≤ C := by rw [div_mul_cancel₀ _ (by positivity)]; exact hC
  have hm : 0 ≤ regionMean R (d/n) := by
    rw [region_mean]
    exact sum_nonneg fun x _ => (siteProb_pos x hdn hu).le
  have hs : 0 < scaleBound C := Real.exp_pos _
  exact (potential_finite R hdn hu he (by unfold peakSite; positivity)
    (fun x => site_bound x hc hd hC hu)).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (rate_bound hn hc hd hC)) hm)

end
end Conditioning.Square
