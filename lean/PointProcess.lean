import MarkedLimit

/-! Weak convergence by bounded continuous functionals on finite measures. -/
namespace Conditioning.Square
open Finset Real Filter Topology MeasureTheory RandomGrid
noncomputable section
open scoped Classical
variable {n : ℕ} {d : ℕ → ℝ} {v T : ℝ}

open Pattern Arrival
open scoped BoundedContinuousFunction

abbrev EdgeSpace := Fin 4 × Set.Ici (0:ℝ) × Set.Icc (0:ℝ) 1

def edgeMark (z : Mark) : EdgeSpace :=
  (z.1,⟨max z.2.1 0,le_max_right z.2.1 0⟩,
    ⟨min (max z.2.2 0) 1,le_min (le_max_right _ _) zero_le_one,min_le_right _ _⟩)

theorem edgeMark_continuous : Continuous edgeMark := by
  unfold edgeMark
  fun_prop

theorem edgeMark_exact (i : Fin 4) {t y : ℝ} (ht : 0 ≤ t) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    edgeMark (i,t,y) = (i,⟨t,ht⟩,⟨y,hy⟩) := by
  simp [edgeMark,max_eq_left ht,max_eq_left hy.1,min_eq_left hy.2]

theorem mark_valid : ∀ᶠ n in atTop, ∀ x : Point n,
    0 ≤ (markPoint x).2.1 ∧ (markPoint x).2.2 ∈ Set.Icc (0:ℝ) 1 := by
  filter_upwards [(width_growth tendsto_id).eventually_gt_atTop 0] with n hn x
  change 0 < widthScale n at hn
  refine ⟨?_,coord_mem _⟩
  change 0 ≤ normal (nearest x) x
  unfold normal depthScale
  positivity

def edgeAtom (z : Mark) := unitAtom (edgeMark z)

theorem edgeAtom_continuous : Continuous edgeAtom :=
  unitAtom_continuous.comp edgeMark_continuous

def isolateMeasure (S : Finset (Point n)) : FiniteMeasure EdgeSpace :=
  ∑ x ∈ iso (triples n) S, edgeAtom (markPoint x)

def processMean (w : Finset (Point n) → ℝ) (F : FiniteMeasure EdgeSpace →ᵇ ℝ) :=
  ∑ S ∈ (univ : Finset (Point n)).powerset, w S * F (isolateMeasure S)

def poissonProcessMean (v : ℝ) (F : FiniteMeasure EdgeSpace →ᵇ ℝ) :=
  poissonTest (criticalMass v) (intensity v) edgeAtom F

theorem process_integrals (hd : ∀ᶠ n in atTop, 0 ≤ d n)
    (hv : Tendsto (fun n => windowCoord n (d n)) atTop (𝓝 v))
    (F : FiniteMeasure EdgeSpace →ᵇ ℝ) :
    Summable (fun k => poissonLayer (criticalMass v) (intensity v) edgeAtom F k 0) ∧
    ∀ k a, Tendsto (fun T => ∑ i, sideIntegral v T (nextIntegrand v edgeAtom F k a) i)
      atTop (𝓝 (intensity v (nextIntegrand v edgeAtom F k a))) := by
  letI : ContinuousAdd (FiniteMeasure EdgeSpace) := weak_add
  have h := marked_limit hd hv edgeAtom_continuous F
  exact ⟨h.1,h.2.1⟩

theorem process_weak (hd : ∀ᶠ n in atTop, 0 ≤ d n)
    (hv : Tendsto (fun n => windowCoord n (d n)) atTop (𝓝 v))
    (F : FiniteMeasure EdgeSpace →ᵇ ℝ) :
    Tendsto (fun n => processMean (n := n) (bernWeight univ (d n/n)) F)
      atTop (𝓝 (poissonProcessMean v F)) ∧
    Tendsto (fun n => processMean (fixedWeight (Point n) (sample d n)) F)
      atTop (𝓝 (poissonProcessMean v F)) := by
  letI : ContinuousAdd (FiniteMeasure EdgeSpace) := weak_add
  exact (marked_limit hd hv edgeAtom_continuous F).2.2

end
end Conditioning.Square
