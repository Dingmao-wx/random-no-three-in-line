import RankLoss
import RandomGrid.ExplicitUpper
import RandomGrid.SampleN

/-! The first-moment upper bound alone yields a uniformly sublinear mean rank. -/
namespace Conditioning.Square
open Finset Real Filter Topology RandomGrid RandomGrid.Coupling Decouple Stein
noncomputable section

theorem rank_first {p : ℝ} (n k : ℕ) (hp : 0 ≤ p) (hu : p ≤ 1) :
    rankMean (M (n := n)) p ≤ k + (n:ℝ)^2 * ((Z (grid n) k:ℝ) * p^k) := by
  have h (s : Finset (Point n)) : (M s:ℝ) ≤ k + (n:ℝ)^2 * (Z s k:ℝ) := by
    by_cases he : k ≤ M s
    · have hz : (1:ℝ) ≤ Z s k := by exact_mod_cast (show 1 ≤ Z s k from (hit_iff s k).mpr he)
      obtain ⟨T,_,_,ht⟩ := maximum_attained s
      have ht' : (M s:ℝ) ≤ (n:ℝ)^2 := by
        rw [← ht,← grid_size]
        exact_mod_cast card_le_card (subset_univ T)
      exact ht'.trans ((le_mul_of_one_le_right (sq_nonneg _) hz).trans
        (le_add_of_nonneg_left (Nat.cast_nonneg k)))
    exact (Nat.cast_le.mpr (le_of_not_ge he)).trans (le_add_of_nonneg_right (by positivity))
  have he : avg p univ (fun s : Finset (Point n) => (Z s k:ℝ)) = (Z (grid n) k:ℝ)*p^k := by
    refine Eq.trans ?_ (bern_first n k p)
    exact sum_congr rfl fun s _ => by
      have hcard := card_sdiff_add_card_eq_card (subset_univ s)
      rw [bernWeight,bern,show (univ \ s).card = univ.card - s.card by omega]
  have hh := avg_linear p univ 1 ((n:ℝ)^2) (fun _ => (k:ℝ)) (fun s : Finset (Point n) => (Z s k:ℝ))
  simp only [one_mul,avg_const,he] at hh
  exact (avg_mono hp hu (fun s _ => h s)).trans_eq hh

theorem sparse_layer (C : ℝ) :
    ∃ k : ℕ → ℕ, Tendsto (fun n => (k n:ℝ)/n) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, ∀ p : ℝ, 0 ≤ p → p ≤ C/n → p ≤ 1 →
        rankMean (M (n := n)) p ≤ k n + (1:ℝ) := by
  let q := tilt sampleDensity 2
  have hq : Regime q := sample_regime.tilt_valid (by norm_num)
  let k := fun n => ⌈π * scale q n⌉₊
  have hk := hq.round_layer Real.pi_pos
  have ht := RandomGrid.Directions.explicit_mean hq Real.pi_pos hk
  rw [mean_eq_weighted,show π - 2/π^2*π^3 = -π by
    have := Real.pi_pos
    field_simp; ring] at ht
  refine ⟨k,?_,?_⟩
  · have ha := hk.mul hq.sparse.sqrt
    rw [Real.sqrt_zero,mul_zero] at ha
    refine ha.congr' ?_
    filter_upwards [hq.scale_top.eventually_gt_atTop 0] with n hn
    change (k n:ℝ)/scale q n * √(depth q n/logN n) = _
    rw [scale] at hn ⊢
    have hp : 0 < √(depth q n/logN n) := pos_of_mul_pos_right hn (Nat.cast_nonneg _)
    have hn' : 0 < (n:ℝ) := pos_of_mul_pos_left hn (Real.sqrt_nonneg _)
    field_simp; ring
  · filter_upwards [ht (π/2) (by positivity),sample_regime.grows.eventually_ge_atTop C,
      hq.speed_over_log.eventually_ge_atTop (4/π),logN_top.eventually_gt_atTop 0,
      eventually_gt_atTop (0:ℕ)] with n hz hd hs hl hn
    intro p hp hc hu
    have hq' : p ≤ q n := by
      rw [show q n = (n:ℝ)⁻¹ * Real.exp (depth sampleDensity n) by
        norm_num [q,tilt,sampleDensity]]
      rw [div_eq_mul_inv,mul_comm] at hc
      exact hc.trans (mul_le_mul_of_nonneg_left
        (by linarith [Real.add_one_le_exp (depth sampleDensity n)]) (by positivity))
    have hh : (-π+π/2)*speed q n ≤ -(logN n + logN n) := by
      rw [le_div_iff₀ hl,div_mul_eq_mul_div,div_le_iff₀ Real.pi_pos] at hs
      linarith only [hs]
    have he : (n:ℝ)^2 * Real.exp (-(logN n + logN n)) = 1 := by
      rw [Real.exp_neg,Real.exp_add,logN,Real.exp_log (by positivity),sq,mul_inv_cancel₀ (by positivity)]
    refine (rank_first n (k n) hp hu).trans (add_le_add le_rfl ?_)
    refine le_trans ?_ he.le
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hp hq' (k n)) (Nat.cast_nonneg _)).trans
        (hz.trans (Real.exp_le_exp.mpr hh))) (sq_nonneg _)

theorem rank_uniform (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℝ, 0 ≤ p → p ≤ C/n → p ≤ 1 →
      rankMean (M (n := n)) p / n < ε := by
  obtain ⟨k,hk,h⟩ := sparse_layer C
  have ht := hk.add (show Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (𝓝 0) from
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at ht
  filter_upwards [ht.eventually_lt_const he,h] with n hn hh
  intro p hp hc hu
  rw [← add_div] at hn
  exact (div_le_div_of_nonneg_right (hh p hp hc hu) (Nat.cast_nonneg _)).trans_lt hn

end
end Conditioning.Square
