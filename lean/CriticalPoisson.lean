import CountVariation
import RegionalMoments

/-! Regional count laws and the critical Bernoulli window. -/
namespace Conditioning.Square
open Finset Real Filter Topology RandomGrid RandomGrid.Scan Conditioning.Factorial
noncomputable section
open scoped Classical

variable {n : ℕ} {d : ℕ → ℝ} {c C μ v : ℝ}

def regionMass (R : Finset (Point n)) (p : ℝ) (k : ℕ) :=
  ∑ s ∈ (univ : Finset (Point n)).powerset.filter
    (fun s => (R ∩ iso (triples n) s).card = k), bernWeight univ p s

theorem weights_eventual (hc : 0 < c) (hd : ∀ᶠ n in atTop, d n ∈ Set.Icc c C) :
    ∀ᶠ n in atTop, ∀ s ∈ (univ : Finset (Point n)).powerset, 0 ≤ bernWeight univ (d n/n) s := by
  have hu : Tendsto (fun n : ℕ => C/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [hd,hu.eventually_lt_const zero_lt_one] with n hn hcn s _
  have hp := hc.trans_le hn.1
  have hq := sub_nonneg.mpr
    ((div_le_div_of_nonneg_right hn.2 (Nat.cast_nonneg (α := ℝ) n)).trans hcn.le)
  unfold bernWeight
  positivity

theorem regional_poisson (hc : 0 < c) (hd : ∀ᶠ n in atTop, d n ∈ Set.Icc c C)
    (R : ∀ n, Finset (Point n))
    (hm : Tendsto (fun n => regionMean (R n) (d n/n)) atTop (𝓝 μ)) (k : ℕ) :
    Tendsto (fun n => regionMass (R n) (d n/n) k) atTop (𝓝 (poissonMass μ k)) :=
  factorial_poisson (fun n => (univ : Finset (Point n)).powerset)
    (fun n => bernWeight univ (d n/n)) (fun n s => (R n ∩ iso (triples n) s).card)
    (weights_eventual hc hd) (regional_moments hc hd R hm) k

theorem regional_poisson_tv (hc : 0 < c) (hd : ∀ᶠ n in atTop, d n ∈ Set.Icc c C)
    (R : ∀ n, Finset (Point n))
    (hm : Tendsto (fun n => regionMean (R n) (d n/n)) atTop (𝓝 μ)) :
    Tendsto (fun n => tv (regionMass (R n) (d n/n)) (poissonMass μ)) atTop (𝓝 0) :=
  factorial_poisson_tv (fun n => (univ : Finset (Point n)).powerset)
    (fun n => bernWeight univ (d n/n)) (fun n s => (R n ∩ iso (triples n) s).card)
    (weights_eventual hc hd) (Eventually.of_forall fun _ => bern_total _)
    (regional_moments hc hd R hm)

theorem window_compact (hd : ∀ᶠ n in atTop, 0 ≤ d n)
    (hv : Tendsto (fun n => windowCoord n (d n)) atTop (𝓝 v)) :
    ∀ᶠ n in atTop, d n ∈ Set.Icc (criticalC/2) (criticalC+1) := by
  have h := window_parameter hd hv
  filter_upwards [h.eventually_const_lt (show criticalC/2 < criticalC by linarith [critical_pos]),
    h.eventually_lt_const (show criticalC < criticalC+1 by linarith)] with n hl hu
  exact ⟨hl.le,hu.le⟩

theorem critical_poisson (hd : ∀ᶠ n in atTop, 0 ≤ d n)
    (hv : Tendsto (fun n => windowCoord n (d n)) atTop (𝓝 v)) (k : ℕ) :
    Tendsto (fun n => regionMass (univ : Finset (Point n)) (d n/n) k) atTop
      (𝓝 (poissonMass (edgeK criticalC * Real.exp (-v)) k)) :=
  regional_poisson (half_pos critical_pos) (window_compact hd hv) (fun _ => univ)
    (critical_mean hd hv) k

theorem critical_poisson_tv (hd : ∀ᶠ n in atTop, 0 ≤ d n)
    (hv : Tendsto (fun n => windowCoord n (d n)) atTop (𝓝 v)) :
    Tendsto (fun n => tv (regionMass (univ : Finset (Point n)) (d n/n))
      (poissonMass (edgeK criticalC * Real.exp (-v)))) atTop (𝓝 0) :=
  regional_poisson_tv (half_pos critical_pos) (window_compact hd hv) (fun _ => univ)
    (critical_mean hd hv)

theorem critical_void (hd : ∀ᶠ n in atTop, 0 ≤ d n)
    (hv : Tendsto (fun n => windowCoord n (d n)) atTop (𝓝 v)) :
    Tendsto (fun n => voidMass n (d n/n)) atTop
      (𝓝 (Real.exp (-(edgeK criticalC * Real.exp (-v))))) := by
  simpa only [regionMass,univ_inter,card_eq_zero,voidMass,poissonMass,pow_zero,
    Nat.factorial_zero,Nat.cast_one,div_one,mul_one] using critical_poisson hd hv 0

end
end Conditioning.Square
