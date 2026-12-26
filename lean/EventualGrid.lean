import GridPower
import GridRankMean

/-! For a fixed release cutoff every global condition holds uniformly in the density. -/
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

theorem eventual_global (hc : 0 < c) (hC : 0 < C) (K : ℕ)
    (hk : 1 ≤ stepExponent c * (k:ℝ)) (hδ : 0 < δ) (hX : 0 < X) :
    ∀ᶠ n : ℕ in atTop, ∀ d ∈ Set.Icc c C, Global n K (jumpBase n c) k c C d δ X := by
  have ht : Tendsto (fun n : ℕ => C/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hv := ht.add (var_rate_zero hc C)
  rw [zero_add] at hv
  have hε : 0 < (δ/4096)^2 := by positivity
  have hn' : Tendsto (fun n : ℕ => c*n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc
  filter_upwards [eventually_gt_atTop (0:ℕ),eventually_ge_atTop K,
    ht.eventually_lt_const (by norm_num : (0:ℝ) < 1/2),
    hn'.eventually_ge_atTop 16384,hn'.eventually_ge_atTop (((1+4098*C^2)/(δ/2))^2),
    (release_rate_zero (K^2) hc C).eventually_lt_const hε,hv.eventually_lt_const hε,
    jump_logs hc,jump_rare hc hC hX,rank_uniform C (by positivity : 0 < X/1024)]
    with n hn hnK hp hs hr hl hv' hb hx hm d hd
  have hd' := hc.trans_le hd.1
  have hu := div_le_div_of_nonneg_right hd.2 (Nat.cast_nonneg (α := ℝ) n)
  have hup := hu.trans hp.le
  have ho := mul_le_mul_of_nonneg_right hd.1 (Nat.cast_nonneg (α := ℝ) n)
  have hB : 0 < jumpBase n c := Nat.ceil_pos.mpr (by positivity)
  refine ⟨hn,hnK,hup,hs.trans ho,?_,hl.le,(add_le_add hu (le_refl _)).trans hv'.le,hB,?_,
    hb,hx d hd hup,?_⟩
  · have ht' := (Real.le_sqrt (by positivity : 0 ≤ (1+4098*C^2)/(δ/2))
      (by positivity : 0 ≤ d*n)).mpr (hr.trans ho)
    have hh := (div_le_iff₀ (by positivity : 0 < δ/2)).mp ht'
    rw [mul_comm (δ/2)]
    exact le_trans (by have := hd.2; gcongr) hh
  · have hdn : d ≤ (n:ℝ) := by
      have hh := (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mp hup
      linarith
    have hh := jump_large hn hk
    rw [sq]
    exact mul_le_mul (hdn.trans hh) hh (Nat.cast_nonneg _) (by positivity)
  · have hh := hm (d/n) (by positivity) hu (by linarith)
    rw [div_lt_iff₀ (by positivity : 0 < (n:ℝ))] at hh
    unfold rankMean at hh
    unfold height
    linarith only [hh]

end
end Conditioning.Bridges
