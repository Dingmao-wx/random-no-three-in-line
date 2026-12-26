import ConditionalProcess

/-! The Laplace functional of the limiting random measure. -/
namespace Conditioning.Square
open Finset Real Filter Topology MeasureTheory RandomGrid
noncomputable section
open scoped Classical
variable {n : ℕ} {d : ℕ → ℝ} {v T : ℝ}

open Pattern Arrival
open scoped BoundedContinuousFunction

theorem intensity_one (v : ℝ) : intensity v (fun _ => 1) = criticalMass v :=
  intensity_mass (Eventually.of_forall fun _ => Real.sqrt_nonneg _) (time_coord v)

theorem intensity_scale (v r : ℝ) {g : Mark → ℝ} (hc : Continuous g) (hg : ∀ z, |g z| ≤ 1) :
    intensity v (fun z => r * g z) = r * intensity v g := by
  have h := (moving_intensity (Eventually.of_forall fun _ => Real.sqrt_nonneg _) (time_coord v)
    (f := fun _ => g) (g := g) (Eventually.of_forall fun _ => hg)
    (fun _ x hx => (hc.tendsto x).comp hx)).1.const_mul r
  simp only [mul_sum,← side_scale] at h
  exact h.limUnder_eq

variable {u : EdgeSpace →ᵇ ℝ}

def laplaceTest (hu : ∀ z, 0 ≤ u z) : FiniteMeasure EdgeSpace →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun a => Real.exp (-(∫ z, u z ∂(↑a : Measure EdgeSpace))),
      Real.continuous_exp.comp
        (FiniteMeasure.continuous_integral_boundedContinuousFunction u).neg⟩ 1 (by
    intro a b
    have h (s : FiniteMeasure EdgeSpace) :
        Real.exp (-(∫ z, u z ∂(↑s : Measure EdgeSpace))) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (integral_nonneg hu))⟩
    rw [Real.dist_eq,abs_le]
    simp only [ContinuousMap.coe_mk]
    constructor <;> linarith [(h a).1,(h b).1,(h a).2,(h b).2])

def oneFactor (u : EdgeSpace →ᵇ ℝ) (z : Mark) := Real.exp (-u (edgeMark z))

theorem laplace_add (hu : ∀ z, 0 ≤ u z) (a : FiniteMeasure EdgeSpace) (z : Mark) :
    laplaceTest hu (a + edgeAtom z) = laplaceTest hu a * oneFactor u z := by
  change Real.exp (-(∫ x, u x ∂((↑a : Measure EdgeSpace) + Measure.dirac (edgeMark z)))) =
    Real.exp (-(∫ x, u x ∂(↑a : Measure EdgeSpace))) * Real.exp (-u (edgeMark z))
  rw [integral_add_measure (u.integrable _) (u.integrable _),integral_dirac,neg_add,Real.exp_add]

theorem laplace_layer (v : ℝ) (hu : ∀ z, 0 ≤ u z) (k : ℕ) (a : FiniteMeasure EdgeSpace) :
    poissonLayer (criticalMass v) (intensity v) edgeAtom (laplaceTest hu) k a =
      Real.exp (-criticalMass v) * (intensity v (oneFactor u) ^ k / k.factorial) * laplaceTest hu a := by
  induction k generalizing a with
  | zero => simp [poissonLayer]
  | succ k ih =>
    have hc : Continuous (oneFactor u) :=
      Real.continuous_exp.comp (u.continuous.comp edgeMark_continuous).neg
    have hg (z : Mark) : |oneFactor u z| ≤ 1 := by
      rw [oneFactor,abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hu _))
    simp only [poissonLayer,ih,laplace_add hu,← mul_assoc]
    rw [intensity_scale v _ hc hg,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
      pow_succ]
    field_simp
    ring

theorem poisson_laplace (v : ℝ) (hu : ∀ z, 0 ≤ u z) :
    poissonProcessMean v (laplaceTest hu) =
      Real.exp (intensity v (oneFactor u) - criticalMass v) := by
  have hz : laplaceTest hu 0 = 1 := by
    change Real.exp (-(∫ x, u x ∂(0 : Measure EdgeSpace))) = 1
    simp
  have h := (NormedSpace.expSeries_div_hasSum_exp ℝ (intensity v (oneFactor u))).mul_left
    (Real.exp (-criticalMass v))
  rw [← Real.exp_eq_exp_ℝ,← Real.exp_add,neg_add_eq_sub] at h
  simp only [poissonProcessMean,poissonTest,laplace_layer,hz,mul_one]
  exact h.tsum_eq

theorem process_laplace (hd : ∀ᶠ n in atTop, 0 ≤ d n)
    (hv : Tendsto (fun n => windowCoord n (d n)) atTop (𝓝 v)) (hu : ∀ z, 0 ≤ u z) :
    Tendsto (fun n => processMean (n := n) (bernWeight univ (d n/n)) (laplaceTest hu)) atTop
      (𝓝 (Real.exp (intensity v (oneFactor u) - criticalMass v))) ∧
    Tendsto (fun n => processMean (fixedWeight (Point n) (sample d n)) (laplaceTest hu)) atTop
      (𝓝 (Real.exp (intensity v (oneFactor u) - criticalMass v))) := by
  rw [← poisson_laplace v hu]
  exact process_weak hd hv _

end
end Conditioning.Square
