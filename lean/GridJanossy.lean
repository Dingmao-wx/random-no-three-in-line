import JanossyLimit
import MovingIntensity

/-! Janossy limits and existence of the successive improper integrals. -/
namespace Conditioning.Square
open Finset Real Filter Topology MeasureTheory RandomGrid
noncomputable section
open scoped Classical
variable {n : ℕ} {d : ℕ → ℝ} {v T : ℝ}

open Pattern
def criticalMass (v : ℝ) := edgeK criticalC * Real.exp (-v)
def gridMarginal (d : ℕ → ℝ) (n : ℕ) := siteProb (n := n) (d n/n)

variable (hd : ∀ᶠ n in atTop, 0 ≤ d n)
  (hv : Tendsto (fun n => windowCoord n (d n)) atTop (𝓝 v))
include hd hv

theorem grid_parameters :
    ∀ᶠ n in atTop, ∀ x, gridMarginal d n x ∈ Set.Icc (0:ℝ) 1 :=
  site_eventual (half_pos critical_pos) (window_compact hd hv)

theorem grid_mass : Tendsto (fun n => ∑ x, gridMarginal d n x) atTop (𝓝 (criticalMass v)) := by
  simpa only [gridExpectation,region_mean,gridMarginal,siteProb,criticalMass] using critical_mean hd hv

theorem grid_collision :
    Tendsto (fun n => ∑ x, gridMarginal d n x ^ 2) atTop (𝓝 0) := by
  let c := criticalC/2
  let C := criticalC+1
  have hc : 0 < c := half_pos critical_pos
  have hC : 0 < C := by unfold C; linarith [critical_pos]
  have hs : 0 ≤ scaleBound C := (Real.exp_pos _).le
  have hz : Tendsto (fun n : ℕ => C/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have he := ((hz.mul_const (scaleBound C)).mul (grid_mass hd hv))
  rw [zero_mul,zero_mul] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun _ => sum_nonneg fun _ _ => sq_nonneg _) ?_
  filter_upwards [window_compact hd hv,grid_parameters hd hv,eventually_gt_atTop 0,
    hz.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num)] with n hn hp hn' hu
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [sq]
  apply mul_le_mul_of_nonneg_right _ (hp x).1
  refine (site_bound x hc hn.1 hn.2 ((div_le_div_of_nonneg_right hn.2
    (by positivity : (0:ℝ) ≤ n)).trans hu.le)).trans ?_
  exact mul_le_mul_of_nonneg_left (div_le_self hs (Real.one_le_rpow
    (show (1:ℝ) ≤ n by exact_mod_cast hn') (by positivity))) (by positivity)

theorem grid_empty_field :
    Tendsto (fun n => fieldWeight (gridMarginal d n) ∅) atTop (𝓝 (Real.exp (-criticalMass v))) := by
  have ha := field_region hd hv (fun _ => univ) (critical_mean hd hv) 0
  simpa [evaluate,Pattern.hits,mul_ite,poissonMass,gridMarginal,criticalMass] using ha

theorem grid_tests :
    TestsConverge (gridMarginal d) (fun _ => markPoint) (intensity v) :=
  fun _ _ hf h => (moving_intensity hd hv hf h).2

variable {M : Type*} [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
  {ψ : Mark → M} {f : M → ℝ}

theorem grid_layer (hψ : Continuous ψ) (hf : ∀ a, |f a| ≤ 1) (hc : Continuous f)
    (k : ℕ) {a : ℕ → M} {b : M} (ha : Tendsto a atTop (𝓝 b)) :
    Tendsto (fun n => janossy (gridMarginal d n) (ψ ∘ markPoint) (fun s => f (a n + s)) k)
      atTop (𝓝 (poissonLayer (criticalMass v) (intensity v) ψ f k b)) :=
  layer_limit (grid_parameters hd hv) (grid_collision hd hv) (grid_empty_field hd hv)
    (grid_tests hd hv) hψ hf hc k ha

def nextIntegrand (v : ℝ) (ψ : Mark → M) (f : M → ℝ) (k : ℕ) (a : M) (z : Mark) :=
  poissonLayer (criticalMass v) (intensity v) ψ f k (a + ψ z)

theorem grid_integral (hψ : Continuous ψ) (hf : ∀ a, |f a| ≤ 1) (hc : Continuous f)
    (k : ℕ) (a : M) :
    Tendsto (fun T => ∑ i, sideIntegral v T (nextIntegrand v ψ f k a) i) atTop
      (𝓝 (intensity v (nextIntegrand v ψ f k a))) := by
  let u (n : ℕ) (z : Mark) := janossy (gridMarginal d n) (ψ ∘ markPoint)
    (fun s => f (a + ψ z + s)) k
  have hu : ∀ᶠ n in atTop, ∀ z, |u n z| ≤ 1 :=
    (grid_parameters hd hv).mono fun n hn z => janossy_le hn _ (fun s => hf (a + ψ z + s)) _
  refine (moving_intensity hd hv hu ?_).1
  intro z x hz
  exact grid_layer hd hv hψ hf hc k ((tendsto_const_nhds (x := a)).add ((hψ.tendsto x).comp hz))

theorem grid_field_limit (hψ : Continuous ψ) (hf : ∀ a, |f a| ≤ 1) (hc : Continuous f) :
    Summable (fun k => poissonLayer (criticalMass v) (intensity v) ψ f k 0) ∧
    Tendsto (fun n => evaluate (fieldWeight (gridMarginal d n)) id
      (fun S => f (∑ x ∈ S, ψ (markPoint x)))) atTop
      (𝓝 (poissonTest (criticalMass v) (intensity v) ψ f)) :=
  marked_sum_limit (grid_parameters hd hv) (grid_mass hd hv) (grid_collision hd hv)
    (grid_empty_field hd hv) (grid_tests hd hv) hψ hf hc

end
end Conditioning.Square
