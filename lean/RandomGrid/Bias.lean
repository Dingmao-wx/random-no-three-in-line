import RandomGrid.MomentRates

/-! Finite hit and size-biased distributions. The logarithms in KL are
only used on the common support. Zero mass contributes zero. -/
namespace RandomGrid
open Finset Real
noncomputable section
namespace Bias
variable {ι : Type*} {s : Finset ι} {w : ι → ℝ} {z : ι → ℕ} {P M θ r : ℝ}

def hit (w : ι → ℝ) (z : ι → ℕ) (P : ℝ) (i : ι) :=
  if z i = 0 then 0 else w i / P

def plant (w : ι → ℝ) (z : ι → ℕ) (M : ℝ) (i : ι) :=
  w i * z i / M

def KL (s : Finset ι) (u v : ι → ℝ) :=
  ∑ i ∈ s, u i * log (u i / v i)

def symmKL (s : Finset ι) (w : ι → ℝ) (z : ι → ℕ) (P M : ℝ) :=
  KL s (hit w z P) (plant w z M) + KL s (plant w z M) (hit w z P)

theorem collect_div (s : Finset ι) (f : ι → ℝ) (d : ℝ) :
    (∑ i ∈ s, f i / d) = (∑ i ∈ s, f i) / d := by
  simp only [div_eq_mul_inv, sum_mul]

theorem hit_sum (hp : 0 < P) (he : ∑ i ∈ s, w i * momentValue (z i) 0 = P) :
    ∑ i ∈ s, hit w z P i = 1 := by
  have hi (i : ι) : hit w z P i = w i * momentValue (z i) 0 / P := by
    by_cases h : z i = 0 <;> simp [hit,h,momentValue]
  simp_rw [hi]
  rw [collect_div,he,div_self hp.ne']

theorem plant_sum (hm : 0 < M) (he : ∑ i ∈ s, w i * (z i : ℝ) = M) :
    ∑ i ∈ s, plant w z M i = 1 := by
  unfold plant
  rw [collect_div, he, div_self hm.ne']

private theorem term_nonneg {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    0 ≤ u * log (u / v) + v * log (v / u) := by
  rw [log_div hu.ne' hv.ne', log_div hv.ne' hu.ne',
    show u*(log u-log v)+v*(log v-log u)=(u-v)*(log u-log v) by ring]
  rcases le_total u v with h|h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
      (sub_nonpos.mpr (log_le_log hu h))
  · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (log_le_log hv h))

theorem symm_nonneg (hw : ∀ i ∈ s, 0 ≤ w i) (hp : 0 < P) (hm : 0 < M) :
    0 ≤ symmKL s w z P M := by
  unfold symmKL KL
  rw [← sum_add_distrib]
  apply sum_nonneg
  intro i hi
  by_cases hz : z i = 0
  · simp [hit,plant,hz]
  rcases (hw i hi).eq_or_lt with h|h
  · simp [hit,plant,← h,hz]
  have hz' : (0:ℝ) < z i := by exact_mod_cast Nat.pos_of_ne_zero hz
  apply term_nonneg
  · rw [hit, if_neg hz]; positivity
  · unfold plant; positivity

private theorem term_upper (w : ℝ) (z : ℕ) (hw : 0 ≤ w)
    (hp : 0 < P) (hm : 0 < M) (ht : 0 < θ) (r : ℝ) :
    let u := if z = 0 then 0 else w / P
    let v := w * z / M
    θ * (u * log (u/v) + v * log (v/u)) ≤
      θ * log (M/P) * (u-v) + (r-1)*v + exp (-r) * (w*(z:ℝ)^(1+θ)/M) := by
  dsimp only
  by_cases hz : z = 0
  · simp [hz, Real.zero_rpow (show 1+θ ≠ 0 by linarith)]
  rcases hw.eq_or_lt with h|h
  · simp [← h,hz]
  rw [if_neg hz]
  have h1 : (1:ℝ) ≤ z := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
  have hz' := zero_lt_one.trans_le h1
  have hu : w/P / (w*z/M) = M/P / (z:ℝ) := by field_simp; ring
  have hv : w*z/M / (w/P) = (z:ℝ) / (M/P) := by field_simp; ring
  have hmp := div_pos hm hp
  rw [hu,hv,log_div hmp.ne' hz'.ne', log_div hz'.ne' hmp.ne', rpow_add hz', rpow_one]
  have hy := log_le_sub_one_of_pos (mul_pos (exp_pos (-r)) (Real.rpow_pos_of_pos hz' θ))
  rw [log_mul (exp_pos _).ne' (Real.rpow_pos_of_pos hz' θ).ne', log_exp, log_rpow hz'] at hy
  have h₂ := mul_le_mul_of_nonneg_left hy (show 0 ≤ w*z/M by positivity)
  have h₃ := mul_nonneg (show 0 ≤ θ*(w/P) by positivity) (log_nonneg h1)
  simp only [div_eq_mul_inv] at h₂ h₃ ⊢
  linarith only [h₂,h₃]

theorem symm_upper (hw : ∀ i ∈ s, 0 ≤ w i) (hp : 0 < P) (hm : 0 < M)
    (hp' : ∑ i ∈ s, w i * momentValue (z i) 0 = P)
    (hm' : ∑ i ∈ s, w i * (z i : ℝ) = M)
    (ht : 0 < θ) (hq : (∑ i ∈ s, w i * (z i : ℝ)^(1+θ)) ≤ exp r * M) :
    θ * symmKL s w z P M ≤ r := by
  unfold symmKL KL
  rw [← sum_add_distrib, mul_sum]
  refine le_trans (sum_le_sum (fun i hi => term_upper (w i) (z i) (hw i hi) hp hm ht r)) ?_
  change (∑ i ∈ s, (θ * log (M/P) * (hit w z P i - plant w z M i) +
    (r-1)*plant w z M i + exp (-r) * (w i*(z i:ℝ)^(1+θ)/M))) ≤ r
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,sum_sub_distrib,
    hit_sum hp hp',plant_sum hm hm',collect_div, exp_neg, inv_mul_eq_div]
  have hb := (div_le_iff₀ hm).mpr hq
  have hh := (div_le_one (exp_pos _)).mpr hb
  linarith

end Bias
end
end RandomGrid
