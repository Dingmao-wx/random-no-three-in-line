import WindowTime

/-! Uniform control of arrivals from a linear cutoff to the end of the order. -/
namespace Conditioning.Square
open Finset Real Filter Topology RandomGrid Slices
noncomputable section
open scoped Classical
variable {n : ℕ} {d : ℕ → ℝ} {v c : ℝ}
open Arrival RandomGrid.Scan Decouple


def lateCut (n : ℕ) := sample (fun _ => 5*criticalC) n

theorem late_cut_limit :
    Tendsto (fun n => (lateCut n:ℝ)/n) atTop (𝓝 (5*criticalC)) :=
  sample_limit (by linarith [critical_pos]) tendsto_const_nhds

theorem late_cut_valid :
    ∀ᶠ n in atTop, 0 < lateCut n ∧ lateCut n ≤ Fintype.card (Point n) :=
  sample_valid (by linarith [critical_pos] : 0 < 5*criticalC) tendsto_const_nhds

theorem double_critical_exponent : (6/π^2)*(2*criticalC)^2 = 4 := by
  have ht : 0 < 6/π^2 := by have := Real.pi_pos; positivity
  rw [mul_pow,criticalC,Real.sq_sqrt (by positivity)]
  field_simp
  ring

theorem late_bound (hn : 0 < n) (ht : 4 ≤ 2*criticalC*n)
    (hm : 4*criticalC*n ≤ lateCut n) (hN : lateCut n ≤ Fintype.card (Point n))
    (hu : 2*criticalC/n ≤ 1/2) :
    Fintype.card (Point n) * Arrival.rate (triples n) (lateCut n) ≤
      2 * scaleBound (2*criticalC) / (n:ℝ)^2 := by
  let p := 2*criticalC/n
  have hc := critical_pos
  have hp : 0 < p := by unfold p; positivity
  have he : Fintype.card (Point n) * p = 2*criticalC*n := by
    simpa only [card_univ] using size_mean n (2*criticalC)
  have ha := late_rate (triples n) hp.le (hu.trans (by norm_num))
    (ht.trans_eq he.symm) (m := lateCut n) (by rw [he]; linarith) hN
  have hb : avg p univ (fun s => ((iso (triples n) s).card:ℝ)) ≤
      Fintype.card (Point n) * (p * (scaleBound (2*criticalC)/(n:ℝ)^4)) := by
    have hr : avg p univ (fun s => ((iso (triples n) s).card:ℝ)) =
        regionMean (univ : Finset (Point n)) p := by
      rw [avg,regionMean]
      apply sum_congr rfl
      intro s _
      rw [univ_inter,mul_comm]
    rw [hr,region_mean]
    refine (sum_le_card_nsmul _ _ (peakSite n (2*criticalC) (2*criticalC))
      (fun x _ => site_bound x (by positivity) le_rfl le_rfl hu)).trans_eq ?_
    rw [nsmul_eq_mul,card_univ,peakSite,double_critical_exponent,
      show (n:ℝ)^(4:ℝ) = (n:ℝ)^4 by norm_cast]
  apply le_of_mul_le_mul_right _ hp
  rw [mul_comm (Fintype.card (Point n):ℝ),mul_assoc]
  refine (ha.trans (mul_le_mul_of_nonneg_left hb (by norm_num))).trans_eq ?_
  simp only [Point,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  field_simp
  ring

theorem late_zero :
    Tendsto (fun n => Fintype.card (Point n) * Arrival.rate (triples n) (lateCut n))
      atTop (𝓝 0) := by
  have hc : 0 < 2*criticalC := by linarith [critical_pos]
  have hu := tendsto_natCast_atTop_atTop (R := ℝ)
  have ht : Tendsto (fun n : ℕ => 2*scaleBound (2*criticalC)/(n:ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hu)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun n => mul_nonneg (Nat.cast_nonneg _) (rate_nn ..)) ?_
  have h₁ : Tendsto (fun n : ℕ => 2*criticalC/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hu
  filter_upwards [eventually_gt_atTop 0,late_cut_valid,
    late_cut_limit.eventually_const_lt (show 4*criticalC < 5*criticalC by linarith [critical_pos]),
    hu.eventually_ge_atTop (4/(2*criticalC)),h₁.eventually_lt_const
      (show (0:ℝ) < 1/2 by norm_num)] with n hn hN hm ht' hp
  exact late_bound hn (by rw [mul_comm]; exact (div_le_iff₀ hc).mp ht')
    ((lt_div_iff₀ (by positivity : (0:ℝ) < n)).mp hm).le hN.2 hp.le

end
end Conditioning.Square
