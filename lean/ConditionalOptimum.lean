import JointLimit
import EventComparison

/-! Conditional Poisson law under observation of the original optimum. -/
namespace Conditioning.Square
open Finset Real Filter Topology RandomGrid RandomGrid.Scan Decouple Stein
noncomputable section
open scoped Classical
variable {n : ℕ} {p c C d μ : ℝ} {x y : Point n}

def givenOptimum (p : ℝ) (U : Regions n) :=
  averageTV p M (countsIn U) (fun D => poissonProduct p U (Stein.event D))

theorem conditional_optimum (hc : 0 < c) (C : ℝ) (s : ℕ → ℕ)
    (hs : Tendsto (fun n => (s n:ℝ)*steinRate n c C) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ d ∈ Set.Icc c C, ∀ U : Regions n, U.Pairwise Disjoint →
      U.length ≤ s n → givenOptimum (d/n) U < ε := by
  have ht : Tendsto (fun n : ℕ => C/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [growing_joint hc C s hs (by positivity : 0 < ε/2),
    ht.eventually_lt_const zero_lt_one,eventually_gt_atTop (0:ℕ)] with n hn hu hn'
  intro d hd U hU hl
  have hp := hc.trans_le hd.1
  have hq : 0 < d/n := by positivity
  have hv := (div_le_div_of_nonneg_right hd.2 (Nat.cast_nonneg n)).trans_lt hu
  have h : Comparison (d/n) M (countsIn U) (poissonProduct (d/n) U) (ε/2) :=
    fun f hf => (hn d hd U hU hl f hf).le
  exact (conditional_bound M (countsIn U) hq hv h).trans_lt (by linarith)

theorem fixed_regions_given_optimum (hc : 0 < c) (C : ℝ) (s : ℕ)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ d ∈ Set.Icc c C, ∀ U : Regions n, U.Pairwise Disjoint →
      U.length ≤ s → givenOptimum (d/n) U < ε := by
  have ht := (stein_rate_zero hc C).const_mul (s:ℝ)
  rw [mul_zero] at ht
  exact conditional_optimum hc C (fun _ => s) ht he

end
end Conditioning.Square
