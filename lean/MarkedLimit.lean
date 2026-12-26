import GridJanossy
import CountingTopology

/-! Bounded continuous tests of sums of marks in both grid models. -/
namespace Conditioning.Square
open Finset Real Filter Topology MeasureTheory RandomGrid
noncomputable section
open scoped Classical BoundedContinuousFunction
variable {n : ℕ} {d : ℕ → ℝ} {v T : ℝ}

open Pattern Arrival

theorem intensity_mass (hd : ∀ᶠ n in atTop, 0 ≤ d n)
    (hv : Tendsto (fun n => windowCoord n (d n)) atTop (𝓝 v)) :
    intensity v (fun _ => 1) = criticalMass v := by
  have ht := grid_tests hd hv (fun _ _ => 1) (fun _ => 1)
    (Eventually.of_forall fun _ _ => by norm_num) (fun _ _ _ => tendsto_const_nhds)
  simp only [mul_one] at ht
  exact tendsto_nhds_unique ht (grid_mass hd hv)

theorem side_scale (i : Fin 4) (g : Mark → ℝ) (r : ℝ) :
    sideIntegral v T (fun z => r * g z) i = r * sideIntegral v T g i := by
  unfold sideIntegral
  simp_rw [show ∀ t y, edgeH criticalC y * Real.exp (-t) * (r * g (i,t,y)) =
    r * (edgeH criticalC y * Real.exp (-t) * g (i,t,y)) from fun _ _ => by ring,
    integral_const_mul]
  ring

variable {M : Type*} [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
  {ψ : Mark → M} {f : M → ℝ}
  (hd : ∀ᶠ n in atTop, 0 ≤ d n)
  (hv : Tendsto (fun n => windowCoord n (d n)) atTop (𝓝 v))
  (hψ : Continuous ψ)
include hd hv hψ

theorem grid_scale (hf : ∀ a, |f a| ≤ 1) (hc : Continuous f) (r : ℝ) (k : ℕ) (a : M) :
    poissonLayer (criticalMass v) (intensity v) ψ (fun s => r * f s) k a =
    r * poissonLayer (criticalMass v) (intensity v) ψ f k a := by
  induction k generalizing a with
  | zero => simp only [poissonLayer]; ring
  | succ k ih =>
    have he := (grid_integral hd hv hψ hf hc k a).const_mul r
    simp only [mul_sum,← side_scale] at he
    simp only [poissonLayer,ih]
    rw [← mul_div_assoc]
    exact congrArg (fun x : ℝ => x / ((k:ℝ)+1)) he.limUnder_eq

def markedAvg (w : Finset (Point n) → ℝ) (ψ : Mark → M) (f : M → ℝ) :=
  evaluate w (iso (triples n)) (fun S => f (∑ x ∈ S, ψ (markPoint x)))

theorem unit_limit (hf : ∀ a, |f a| ≤ 1) (hc : Continuous f) :
    Summable (fun k => poissonLayer (criticalMass v) (intensity v) ψ f k 0) ∧
    Tendsto (fun n => markedAvg (n := n) (bernWeight univ (d n/n)) ψ f) atTop
      (𝓝 (poissonTest (criticalMass v) (intensity v) ψ f)) ∧
    Tendsto (fun n => markedAvg (fixedWeight (Point n) (sample d n)) ψ f) atTop
      (𝓝 (poissonTest (criticalMass v) (intensity v) ψ f)) := by
  obtain ⟨hs,hi⟩ := grid_field_limit hd hv hψ hf hc
  let g (n : ℕ) (S : Finset (Point n)) := f (∑ x ∈ S, ψ (markPoint x))
  have hg : ∀ n S, |g n S| ≤ 1 := fun _ _ => hf _
  have hb := (independent_test_limit (half_pos critical_pos) (window_compact hd hv)
    (critical_mean hd hv) g hg).add hi
  simp only [gridMarginal,g,sub_add_cancel,zero_add] at hb
  refine ⟨hs,hb,?_⟩
  simpa only [markedAvg,g,sub_add_cancel,zero_add] using (transfer_test hd hv g hg).add hb

theorem marked_limit (F : M →ᵇ ℝ) :
    Summable (fun k => poissonLayer (criticalMass v) (intensity v) ψ F k 0) ∧
    (∀ k a, Tendsto (fun T => ∑ i, sideIntegral v T (nextIntegrand v ψ F k a) i) atTop
      (𝓝 (intensity v (nextIntegrand v ψ F k a)))) ∧
    Tendsto (fun n => markedAvg (n := n) (bernWeight univ (d n/n)) ψ F) atTop
      (𝓝 (poissonTest (criticalMass v) (intensity v) ψ F)) ∧
    Tendsto (fun n => markedAvg (fixedWeight (Point n) (sample d n)) ψ F) atTop
      (𝓝 (poissonTest (criticalMass v) (intensity v) ψ F)) := by
  let r := ‖F‖+1
  let g (a : M) := F a / r
  have hr : 0 < r := by unfold r; positivity
  have hg (a : M) : |g a| ≤ 1 := by
    rw [show g a = F a / r from rfl,abs_div,abs_of_pos hr,div_le_iff₀ hr,one_mul,← Real.norm_eq_abs]
    exact (F.norm_coe_le_norm _).trans (le_add_of_nonneg_right zero_le_one)
  have hc : Continuous g := F.continuous.div_const _
  have he : (F : M → ℝ) = fun a => r * g a :=
    funext fun a => (mul_div_cancel₀ (F a) hr.ne').symm
  obtain ⟨hs,hb,hu⟩ := unit_limit hd hv hψ hg hc
  have ha (n : ℕ) (w : Finset (Point n) → ℝ) :
      markedAvg w ψ F = r * markedAvg w ψ g := by
    rw [he,markedAvg,markedAvg,evaluate,evaluate,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have hl (k : ℕ) (a : M) : poissonLayer (criticalMass v) (intensity v) ψ F k a =
      r * poissonLayer (criticalMass v) (intensity v) ψ g k a := by
    rw [he,grid_scale hd hv hψ hg hc]
  have ht : poissonTest (criticalMass v) (intensity v) ψ F =
      r * poissonTest (criticalMass v) (intensity v) ψ g := by
    simp only [poissonTest,hl,tsum_mul_left]
  simp only [ha,hl,ht]
  refine ⟨hs.mul_left r,?_,hb.const_mul r,hu.const_mul r⟩
  intro k a
  have h := (grid_integral hd hv hψ hg hc k a).const_mul r
  simp only [mul_sum,← side_scale,nextIntegrand] at h
  unfold nextIntegrand
  simp only [hl]
  have he' : intensity v (fun z => r * poissonLayer (criticalMass v) (intensity v) ψ g k (a + ψ z)) =
      r * intensity v (nextIntegrand v ψ g k a) := h.limUnder_eq
  rw [he']
  exact h

end
end Conditioning.Square
