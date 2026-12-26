import SpatialIntensity

/-! Joint distributions of nearest-side box counts and tail control in both models. -/
namespace Conditioning.Square
open Finset Real Filter Topology RandomGrid Slices
noncomputable section
open scoped Classical
variable {n : ℕ} {d : ℕ → ℝ} {v c : ℝ}
open Arrival RandomGrid.Scan Decouple
open Pattern
variable {ι : Type*} [Fintype ι] [DecidableEq ι]


theorem critical_identity : 6/π^2*criticalC^2 = 1 := by
  have ha : 0 < 6/π^2 := by have := Real.pi_pos; positivity
  rw [criticalC,Real.sq_sqrt (by positivity),mul_div_cancel₀ _ ha.ne']

theorem strip_density (T Y : ℝ) :
    stripConstant criticalC T Y = criticalC * (∫ y in (0:ℝ)..Y, edgeH criticalC y) *
      (1-Real.exp (-T)) := by
  have hp := critical_pos
  have he : 1 / ((6/π^2)*criticalC) = criticalC := by
    have := Real.pi_pos
    rw [div_eq_iff (by positivity)]
    linear_combination -critical_identity
  rw [stripConstant,he,neg_mul,critical_identity,neg_one_mul]

theorem EdgeBox.mass_formula (B : EdgeBox) (v : ℝ) :
    B.massAt v = criticalC * Real.exp (-v) * (∫ y in B.y₀..B.y₁, edgeH criticalC y) *
      (Real.exp (-B.t₀)-Real.exp (-B.t₁)) := by
  have hc := edgeH_continuous critical_pos.le
  have h₁ := (hc.mono (show Set.uIcc 0 B.y₀ ⊆ Set.Icc (0:ℝ) 1 by
    rw [Set.uIcc_of_le B.hy]
    exact Set.Icc_subset_Icc le_rfl (B.hy'.trans B.hu))).intervalIntegrable
      (μ := MeasureTheory.volume)
  have h₂ := (hc.mono (show Set.uIcc B.y₀ B.y₁ ⊆ Set.Icc (0:ℝ) 1 by
    rw [Set.uIcc_of_le B.hy']
    exact Set.Icc_subset_Icc B.hy B.hu)).intervalIntegrable (μ := MeasureTheory.volume)
  simp only [massAt,strip_density,← intervalIntegral.integral_add_adjacent_intervals h₁ h₂]
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem boxes_disjoint (B : ι → EdgeBox)
    (hb : Pairwise fun i j => Disjoint (B i).carrier (B j).carrier) (n : ℕ) :
    Pairwise fun i j => Disjoint ((B i).sites n) ((B j).sites n) := by
  intro i j hij
  apply disjoint_left.mpr
  intro x hi hj
  exact Set.disjoint_left.mp (hb hij) (((B i).mem x).mp hi) (((B j).mem x).mp hj)

theorem spatial_counts (hd : ∀ᶠ n in atTop, 0 ≤ d n)
    (hv : Tendsto (fun n => windowCoord n (d n)) atTop (𝓝 v))
    (B : ι → EdgeBox) (hb : Pairwise fun i j => Disjoint (B i).carrier (B j).carrier)
    (k : ι → ℕ) :
    Tendsto (fun n => jointRegionMass (bernWeight univ (d n/n))
      (fun i => (B i).sites n) k) atTop (𝓝 (∏ i, poissonMass ((B i).massAt v) (k i))) ∧
    Tendsto (fun n => jointRegionMass (fixedWeight (Point n) (sample d n))
      (fun i => (B i).sites n) k) atTop (𝓝 (∏ i, poissonMass ((B i).massAt v) (k i))) :=
  joint_regions hd hv (fun n i => (B i).sites n) (fun i => (B i).massAt v)
    (Eventually.of_forall (boxes_disjoint B hb)) (fun i => (B i).mean_limit hd hv) k

theorem normal_tail (hd : ∀ᶠ n in atTop, 0 ≤ d n)
    (hv : Tendsto (fun n => windowCoord n (d n)) atTop (𝓝 v)) {T : ℝ} (hT : 0 ≤ T) :
    Tendsto (fun n => regionMean (boundaryBand n T)ᶜ (d n/n)) atTop
      (𝓝 (edgeK criticalC * Real.exp (-v) * Real.exp (-T))) ∧
    Tendsto (fun n => fixedRegionMean (boundaryBand n T)ᶜ (sample d n)) atTop
      (𝓝 (edgeK criticalC * Real.exp (-v) * Real.exp (-T))) := by
  suffices ht : Tendsto (fun n => regionMean (boundaryBand n T)ᶜ (d n/n)) atTop
      (𝓝 (edgeK criticalC * Real.exp (-v) * Real.exp (-T))) from
    ⟨ht,fixed_region_mean hd hv (fun n => (boundaryBand n T)ᶜ) ht⟩
  have h := (critical_mean hd hv).sub (critical_band hd hv hT)
  rw [strip_full,neg_mul,critical_identity,neg_one_mul] at h
  have he : edgeK criticalC * Real.exp (-v) -
      4 * (edgeK criticalC/4 * (1-Real.exp (-T))*Real.exp (-v)) =
        edgeK criticalC * Real.exp (-v)*Real.exp (-T) := by ring
  rw [he] at h
  exact h.congr' (Eventually.of_forall fun n =>
    (difference_mean (subset_univ (boundaryBand n T)) (d n/n)).symm)

theorem normal_tight (hd : ∀ᶠ n in atTop, 0 ≤ d n)
    (hv : Tendsto (fun n => windowCoord n (d n)) atTop (𝓝 v)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ᶠ n in atTop,
      regionMean (boundaryBand n T)ᶜ (d n/n) < ε ∧
      fixedRegionMean (boundaryBand n T)ᶜ (sample d n) < ε := by
  have h : Tendsto (fun T : ℝ => edgeK criticalC * Real.exp (-v)*Real.exp (-T)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul
      (edgeK criticalC * Real.exp (-v))
  filter_upwards [eventually_ge_atTop 0,h.eventually_lt_const he] with T ht hε
  obtain ⟨ha,hb⟩ := normal_tail hd hv ht
  exact (ha.eventually_lt_const hε).and (hb.eventually_lt_const hε)

end
end Conditioning.Square
