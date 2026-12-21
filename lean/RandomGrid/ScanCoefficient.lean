import RandomGrid.OutputSize
import RandomGrid.Prepare

/-! Uniform control of the entropy coefficient at the sparse scale. -/
namespace RandomGrid.Scan.Params
open Coupling Real Directions Filter Finset Topology
noncomputable section
variable {n k : ℕ} {C : ℝ} {c : Params n}

def coefficient (n : ℕ) (t : ℝ) :=
  (1+2*(1/logN n^32))*exp (2*(2*(1/logN n^30)+2*(2*t+1/logN n^12+1/logN n^32))*3^2)

theorem coefficient_limit {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n => coefficient n (t n)) atTop (𝓝 1) := by
  have he (a : ℕ) (ha : a ≠ 0) : Tendsto (fun n => 1/logN n^a) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop ha).comp logN_top)
  have hβ := he 32 (by decide)
  have hτ := he 12 (by decide)
  have hρ := he 30 (by decide)
  have hh := ((hρ.const_mul 2).add ((((ht.const_mul 2).add hτ).add hβ).const_mul 2))
  simpa only [Function.comp_def,coefficient,mul_zero,zero_add,add_zero,zero_mul,exp_zero,one_mul]
    using ((hβ.const_mul 2).const_add 1).mul (Real.continuous_exp.continuousAt.tendsto.comp ((hh.const_mul 2).mul_const ((3:ℝ)^2)))

theorem log_mass (hn : 0 < n) (hk : 0 < k) (hc : 0 < C)
    {u : ℝ} (hu : u ≤ (3*C*((k:ℝ)/n))/n) (hp : 0 < u) :
    log ((grid n).card:ℝ)-log (k:ℝ)-log (3*C+1) ≤ -log u := by
  have he : u ≤ (3*C+1)*k/(n:ℝ)^2 := by
    refine hu.trans ?_
    rw [← mul_div_assoc,← div_mul_eq_div_div,← sq]
    gcongr
    linarith
  have hh := log_le_log hp he
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at hh
  rw [grid_size]
  linarith

theorem Tuning.entropy (h : c.Tuning) (hk : 0 < k) (hc : 0 < C)
    {w : Point n → ℝ} (hw : c.u = fun x => target n k*w x)
    (hu : ∀ x, c.u x ≤ (3*C*((k:ℝ)/n))/n) :
    c.output.mean*(log ((grid n).card:ℝ)-log (k:ℝ)-log (3*C+1)) -
      coefficient n (3*C*((k:ℝ)/n))*target n k^3*tripleWeight w ≤ c.output.entropy := by
  let t := 3*C*((k:ℝ)/n)
  have ht : 0 ≤ t := by unfold t; positivity
  have he : coefficient n t = c.riskFactor (2*t) := by
    rw [riskFactor,chargeBound,h.beta,h.tau,h.rho]
    rfl
  have hh (d : Dir n) (x : Point n) : lineLoad c.u d x ≤ 2*t :=
    (load_bound ht hu d x).trans (div_le_self (by positivity) (by exact_mod_cast ht_pos d))
  rw [he]
  exact entropy_scaled (by positivity) hh (fun x => log_mass h.pos hk hc (hu x)) hw

end
end RandomGrid.Scan.Params
