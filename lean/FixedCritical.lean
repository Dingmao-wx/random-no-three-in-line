import GridBracket

/-! Full-grid isolation in a uniform sample of exactly floor(d n * n) sites. -/
namespace Conditioning.Square
open Finset Real Filter Topology RandomGrid Slices
noncomputable section
open scoped Classical
variable {n : ℕ} {d : ℕ → ℝ} {v c : ℝ}

open Conditioning.Factorial Decouple RandomGrid.Scan

def fixedExpectation (n m : ℕ) :=
  slice (univ : Finset (Point n)) m (fun s => ((iso (triples n) s).card:ℝ))

def fixedCounts (n m : ℕ) :=
  levelProb (triples n) (univ : Finset (Point n)) m

theorem uniform_counts (n m : ℕ) :
    uniformMass (univ : Finset (Point n)) m
      (Slices.count (triples n) univ) = fixedCounts n m := by
  funext k
  simp only [uniformMass,mass,Slices.count,univ_inter,sum_const,nsmul_eq_mul,
    fixedCounts,levelProb,← mul_div_assoc,mul_one]

theorem independent_counts (n : ℕ) (p : ℝ) :
    independentMass (univ : Finset (Point n)) p
      (Slices.count (triples n) univ) = regionMass (univ : Finset (Point n)) p := rfl

theorem shifted_mean (hd : ∀ᶠ n in atTop, 0 ≤ d n)
    (hv : Tendsto (fun n => windowCoord n (d n)) atTop (𝓝 v)) (a : ℝ) :
    Tendsto (fun n => avg (shift d a n/n) (univ : Finset (Point n))
      (fun s => (Slices.count (triples n) univ s:ℝ))) atTop
        (𝓝 (edgeK criticalC * Real.exp (-v))) := by
  have h := shift_limit (window_parameter hd hv) a
  refine (critical_mean ((h.eventually_const_lt critical_pos).mono fun _ hi => hi.le)
    (shift_window hd hv a)).congr' (Eventually.of_forall fun n => ?_)
  unfold gridExpectation regionMean avg Slices.count
  apply sum_congr rfl
  intro s _
  rw [mul_comm]

theorem fixed_critical_mean (hd : ∀ᶠ n in atTop, 0 ≤ d n)
    (hv : Tendsto (fun n => windowCoord n (d n)) atTop (𝓝 v)) :
    Tendsto (fun n => fixedExpectation n (sample d n)) atTop
      (𝓝 (edgeK criticalC * Real.exp (-v))) := by
  have ht := (grid_bracket critical_pos (window_parameter hd hv)).squeeze
    (fun n => count_deletion (triples n) univ)
    (shifted_mean hd hv (-2)) (shifted_mean hd hv 2)
  simpa only [Slices.count,univ_inter,fixedExpectation] using ht

theorem shifted_counts (hd : ∀ᶠ n in atTop, 0 ≤ d n)
    (hv : Tendsto (fun n => windowCoord n (d n)) atTop (𝓝 v)) (a : ℝ) (k : ℕ) :
    Tendsto (fun n => independentMass (univ : Finset (Point n)) (shift d a n/n)
      (Slices.count (triples n) univ) k) atTop
        (𝓝 (poissonMass (edgeK criticalC * Real.exp (-v)) k)) := by
  have h := shift_limit (window_parameter hd hv) a
  exact critical_poisson ((h.eventually_const_lt critical_pos).mono fun _ hi => hi.le)
    (shift_window hd hv a) k

theorem fixed_critical_poisson (hd : ∀ᶠ n in atTop, 0 ≤ d n)
    (hv : Tendsto (fun n => windowCoord n (d n)) atTop (𝓝 v)) (k : ℕ) :
    Tendsto (fun n => fixedCounts n (sample d n) k) atTop
      (𝓝 (poissonMass (edgeK criticalC * Real.exp (-v)) k)) := by
  simp_rw [← uniform_counts]
  exact (grid_bracket critical_pos (window_parameter hd hv)).count_limit
    (fun n => Slices.count (triples n) univ) (fun n => cap_deletion (triples n) univ)
    (shifted_counts hd hv (-2)) (shifted_counts hd hv 2) k

theorem fixed_critical_tv (hd : ∀ᶠ n in atTop, 0 ≤ d n)
    (hv : Tendsto (fun n => windowCoord n (d n)) atTop (𝓝 v)) :
    Tendsto (fun n => tv (fixedCounts n (sample d n))
      (poissonMass (edgeK criticalC * Real.exp (-v)))) atTop (𝓝 0) := by
  simp_rw [← uniform_counts]
  exact (grid_bracket critical_pos (window_parameter hd hv)).count_tv
    (fun n => Slices.count (triples n) univ) (fun n => cap_deletion (triples n) univ)
    (poisson_total _) (shifted_counts hd hv (-2)) (shifted_counts hd hv 2)

theorem fixed_critical_void (hd : ∀ᶠ n in atTop, 0 ≤ d n)
    (hv : Tendsto (fun n => windowCoord n (d n)) atTop (𝓝 v)) :
    Tendsto (fun n => fixedCounts n (sample d n) 0) atTop
      (𝓝 (Real.exp (-(edgeK criticalC * Real.exp (-v))))) := by
  simpa only [poissonMass,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,mul_one]
    using fixed_critical_poisson hd hv 0

end
end Conditioning.Square
