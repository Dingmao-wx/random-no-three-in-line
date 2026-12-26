import PointProcess

/-! The conditional location law has no dependence on the position in the window. -/
namespace Conditioning.Square
open Finset Real Filter Topology MeasureTheory RandomGrid
noncomputable section
open scoped Classical
variable {n : ℕ} {d : ℕ → ℝ} {v T : ℝ}

open Pattern Arrival
open scoped BoundedContinuousFunction

def iidLayer (F : FiniteMeasure EdgeSpace →ᵇ ℝ) : ℕ → FiniteMeasure EdgeSpace → ℝ
  | 0, a => F a
  | k+1, a => intensity 0 (fun z => iidLayer F k (a + edgeAtom z)) / criticalMass 0

theorem criticalMass_pos (v : ℝ) : 0 < criticalMass v :=
  mul_pos (edgeK_pos critical_pos) (Real.exp_pos _)

theorem count_positive (v : ℝ) (k : ℕ) : 0 < poissonMass (criticalMass v) k := by
  have := criticalMass_pos v
  unfold poissonMass
  positivity

theorem side_zero (g : Mark → ℝ) (i : Fin 4) :
    sideIntegral v T g i = Real.exp (-v) * sideIntegral 0 T g i := by
  simp only [sideIntegral,neg_zero,Real.exp_zero,mul_one]
  ring

variable (hd : ∀ᶠ n in atTop, 0 ≤ d n)
    (hv : Tendsto (fun n => windowCoord n (d n)) atTop (𝓝 v))
include hd hv

theorem iid_identification (F : FiniteMeasure EdgeSpace →ᵇ ℝ) (k : ℕ)
    (a : FiniteMeasure EdgeSpace) :
    poissonLayer (criticalMass v) (intensity v) edgeAtom F k a =
      poissonMass (criticalMass v) k * iidLayer F k a ∧
    Tendsto (fun T => ∑ i, sideIntegral 0 T (fun z => iidLayer F k (a + edgeAtom z)) i)
      atTop (𝓝 (intensity 0 (fun z => iidLayer F k (a + edgeAtom z)))) := by
  have step : ∀ (j : ℕ) (b : FiniteMeasure EdgeSpace),
        (∀ a, poissonLayer (criticalMass v) (intensity v) edgeAtom F j a =
          poissonMass (criticalMass v) j * iidLayer F j a) →
        (let g := fun z => iidLayer F j (b + edgeAtom z)
         let r := poissonMass (criticalMass v) j * Real.exp (-v)
         intensity v (nextIntegrand v edgeAtom F j b) = r * intensity 0 g ∧
         Tendsto (fun T => ∑ i, sideIntegral 0 T g i) atTop (𝓝 (intensity 0 g))) := by
      intro j b h
      let g := fun z => iidLayer F j (b + edgeAtom z)
      let r := poissonMass (criticalMass v) j * Real.exp (-v)
      have hr : 0 < r := mul_pos (count_positive v j) (Real.exp_pos _)
      have he (T : ℝ) : (∑ i, sideIntegral v T (nextIntegrand v edgeAtom F j b) i) =
          r * ∑ i, sideIntegral 0 T g i := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        unfold nextIntegrand
        simp only [h,side_scale]
        rw [side_zero (v := v)]
        unfold r g
        ring
      have ht := (process_integrals hd hv F).2 j b
      simp only [he] at ht
      have hl := ht.div_const r
      simp only [mul_div_cancel_left₀ _ hr.ne'] at hl
      have hx : intensity 0 g = intensity v (nextIntegrand v edgeAtom F j b) / r :=
        hl.limUnder_eq
      change _ = r * intensity 0 g ∧ Tendsto _ _ (𝓝 (intensity 0 g))
      rw [hx,mul_div_cancel₀ _ hr.ne']
      exact ⟨rfl,hl⟩
  have main (j : ℕ) (b : FiniteMeasure EdgeSpace) :
      poissonLayer (criticalMass v) (intensity v) edgeAtom F j b =
        poissonMass (criticalMass v) j * iidLayer F j b := by
    induction j generalizing b with
    | zero => simp [poissonLayer,poissonMass,iidLayer]
    | succ j ih =>
      have hs := (step j b ih).1
      unfold nextIntegrand at hs
      rw [poissonLayer,iidLayer,hs]
      simp only [poissonMass,criticalMass,neg_zero,Real.exp_zero,mul_one,
        Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
      have := edgeK_pos critical_pos
      field_simp
      ring
  exact ⟨main k a,(step k a (main k)).2⟩

theorem process_mixture (F : FiniteMeasure EdgeSpace →ᵇ ℝ) :
    HasSum (fun k => poissonMass (criticalMass v) k * iidLayer F k 0)
      (poissonProcessMean v F) :=
  (process_integrals hd hv F).1.hasSum.congr_fun fun k => (iid_identification hd hv F k 0).1.symm

end
end Conditioning.Square
