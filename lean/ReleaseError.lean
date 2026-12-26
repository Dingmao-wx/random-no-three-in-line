import RankLoss

/-! Scalar estimates for the two cutoffs. -/
namespace Conditioning.Stein
open Real
noncomputable section

theorem scale_release {δ μ L D : ℝ} (hd : 0 < δ) (hu : δ ≤ 1) (hm : δ ≤ μ)
    (ha : (1 + 1/δ)/δ^2 ≤ D) (hl : μ*D ≤ L) :
    1 ≤ L ∧ μ + 1 ≤ δ^2*L := by
  have hb : μ+1 ≤ δ^2*L := by
    have h := mul_le_mul_of_nonneg_left ha (hd.le.trans hm)
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at h
    have hi : 1 ≤ μ*(1/δ) := by rw [← mul_div_assoc,mul_one]; exact (one_le_div hd).mpr hm
    linarith only [hi,h,mul_le_mul_of_nonneg_left hl (sq_nonneg δ)]
  have hL : 0 < L := pos_of_mul_pos_right (by linarith : 0 < δ^2*L) (sq_nonneg δ)
  have hc := mul_le_mul_of_nonneg_right (show δ^2 ≤ 1 by nlinarith) hL.le
  exact ⟨by linarith only [hc,hb,hd,hm],hb⟩

theorem release_penalty {δ μ L v V F : ℝ} (hd : 0 < δ) (hu : δ ≤ 1) (hl : 1 ≤ L)
    (hm : μ+1 ≤ δ^2*L) (hv : v ≤ L) (hV : V ≤ 2*μ) (hf : F ≤ 3*δ*L)
    (hp : 0 ≤ μ) :
    penalty L (√(v+L)+√v) μ (√V) F ≤ 62*δ := by
  have hL := zero_lt_one.trans_le hl
  have hk : √(v+L)+√v ≤ 3*√L := by
    have hh := Real.sqrt_le_sqrt (show v+L ≤ 4*L by linarith)
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show √(4:ℝ) = 2 by convert (Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)) using 2; norm_num] at hh
    linarith [Real.sqrt_le_sqrt hv]
  have hs : 3*√V + 1 ≤ 7*(δ*√L) := by
    have ht := Real.sqrt_le_sqrt hm
    rw [Real.sqrt_mul (sq_nonneg δ),Real.sqrt_sq hd.le] at ht
    have hh := Real.sqrt_le_sqrt (show V ≤ 4*(μ+1) by linarith)
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show √(4:ℝ) = 2 by convert (Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)) using 2; norm_num] at hh
    linarith only [ht,hh,Real.one_le_sqrt.mpr (show 1 ≤ μ+1 by linarith)]
  have hb : 2*(√(v+L)+√v)*(3*√V+1) ≤ 42*δ*L := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hk (by norm_num : (0:ℝ) ≤ 2)) hs
      (by positivity) (by positivity)).trans_eq ?_
    linear_combination 42 * δ * Real.sq_sqrt hL.le
  rw [penalty,div_le_iff₀ hL]
  linarith only [hb,hf,hm,mul_le_mul_of_nonneg_right (show δ^2 ≤ δ by nlinarith) hL.le]

theorem release_block {p k t N B L v r δ : ℝ} (hk : 0 ≤ k) (ht : 0 < t)
    (hn : 0 ≤ N) (hl : 1 ≤ L) (hv : v ≤ L) (hu : p ≤ δ)
    (ha : N*p^2 ≤ B) (hb : 3*k*B ≤ t*δ) (hr : p*k*r*t ≤ δ) :
    p * (L + k * (r * (t*L) + N * (p * (L^2 + v + L)) / (t*L))) ≤ 3*δ*L := by
  have hL := zero_lt_one.trans_le hl
  have h₁ : p*k*(N*(p*(L^2+v+L))/(t*L)) ≤ δ*L := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    have hh := mul_le_mul_of_nonneg_left (show L^2+v+L ≤ 3*L^2 by nlinarith)
      (show 0 ≤ k*N*p^2 by positivity)
    linarith only [hh,mul_le_mul_of_nonneg_right ha (show 0 ≤ 3*k*L^2 by positivity),
      mul_le_mul_of_nonneg_right hb (sq_nonneg L)]
  linarith only [h₁,mul_le_mul_of_nonneg_right hr hL.le,mul_le_mul_of_nonneg_right hu hL.le]

end
end Conditioning.Stein
