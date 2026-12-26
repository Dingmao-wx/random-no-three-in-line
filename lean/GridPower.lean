import GlobalBudget

/-! A polynomial jump base accommodates all widths while suppressing rare-site errors. -/
namespace Conditioning.Bridges
open Filter Topology
open Finset Real Decouple Stein Slices Square RandomGrid
noncomputable section
open scoped Classical
variable {n K m : ℕ} {p : ℝ}
variable {c C d a b : ℝ} {U : Regions n} {R : Finset (Point n)}
variable {f : ℕ → List ℕ → ℝ}
variable {s S k B : ℕ} {δ A : ℝ}
variable {Y X : ℝ}

def stepExponent (c : ℝ) := (6/π^2)*c^2/3
def jumpBase (n : ℕ) (c : ℝ) := ⌈(n:ℝ)^(stepExponent c)⌉₊

theorem step_pos (hc : 0 < c) : 0 < stepExponent c := by
  have := Real.pi_pos
  unfold stepExponent
  positivity

theorem choose_depth (hc : 0 < c) : ∃ k : ℕ, 1 ≤ stepExponent c * (k:ℝ) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1 / stepExponent c)
  exact ⟨k,by rw [mul_comm]; exact ((div_lt_iff₀ (step_pos hc)).mp hk).le⟩

theorem jump_large (hn : 0 < n) (hk : 1 ≤ stepExponent c * (k:ℝ)) :
    (n:ℝ) ≤ (jumpBase n c:ℝ)^k := by
  have hh := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ n by exact_mod_cast hn) hk
  rw [Real.rpow_one,Real.rpow_mul_natCast (Nat.cast_nonneg _)] at hh
  exact hh.trans (pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) _)

theorem jump_logs (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, log (n:ℝ)+1 ≤ jumpBase n c := by
  have hr := step_pos hc
  have hl : Tendsto (fun n : ℕ => log (n:ℝ)/(n:ℝ)^stepExponent c) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hh : Tendsto (fun n : ℕ => 1/(n:ℝ)^stepExponent c) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop)
  have ht := hl.add hh
  rw [add_zero] at ht
  filter_upwards [ht.eventually_lt_const zero_lt_one,eventually_gt_atTop (0:ℕ)] with n h hn
  rw [← add_div,div_lt_iff₀ (by positivity),one_mul] at h
  exact h.le.trans (Nat.le_ceil _)

theorem all_peak (hc : 0 < c) (hd : c ≤ d) (hC : d ≤ C) (hu : d/n ≤ 1/2) :
    allMean n (d/n) ≤ (n:ℝ)^2 * peakSite n c C := by
  rw [allMean,region_mean]
  refine (sum_le_sum (s := (univ : Finset (Point n)))
    (fun x _ => site_bound x hc hd hC hu)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul]
  simp [Point,Fintype.card_prod,pow_two]

theorem jump_rare (hc : 0 < c) (hC : 0 < C) (hX : 0 < X) :
    ∀ᶠ n : ℕ in atTop, ∀ d ∈ Set.Icc c C, d/n ≤ 1/2 →
      2048 * allMean n (d/n) * (jumpBase n c:ℝ)^2 ≤ n*X := by
  have ht : Tendsto (fun n : ℕ => 8192*C*scaleBound C/(n:ℝ)^stepExponent c) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (step_pos hc)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [ht.eventually_lt_const hX,eventually_gt_atTop (0:ℕ)] with n h hn d hd hu
  have hx : 0 < scaleBound C := Real.exp_pos _
  have hb : (jumpBase n c:ℝ) ≤ 2*(n:ℝ)^stepExponent c := by
    have hh := Real.one_le_rpow (show (1:ℝ) ≤ n by exact_mod_cast hn) (step_pos hc).le
    exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ (n:ℝ)^stepExponent c)).le.trans (by linarith)
  have hq : 0 ≤ peakSite n c C := by unfold peakSite; positivity
  have hm := all_peak hc hd.1 hd.2 hu
  calc
    _ ≤ 2048*((n:ℝ)^2 * peakSite n c C)*(2*(n:ℝ)^stepExponent c)^2 := by gcongr
    _ = n * (8192*C*scaleBound C/(n:ℝ)^stepExponent c) := by
      have he : (n:ℝ)^((6/π^2)*c^2) = ((n:ℝ)^stepExponent c)^3 := by
        rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
        congr 1
        unfold stepExponent
        push_cast
        ring
      rw [peakSite,he]
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg _)

end
end Conditioning.Bridges
