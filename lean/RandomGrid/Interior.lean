import RandomGrid.KernelLaw

/-! Smooth interior densities suffice for the energy infimum. Plane
densities here are with respect to Lebesgue measure. Their values are
multiplied by four when using uniform area on the square. -/
namespace RandomGrid.Directions
open Real MeasureTheory Metric
open scoped ContDiff
noncomputable section

structure Interior (μ : Measure Box) (f : Plane → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f
  inside : tsupport f ⊆ ball (0:Plane) 1
  law : μ.map Subtype.val = volume.withDensity (fun y => ENNReal.ofReal (f y))

variable {μ : Measure Box} [IsProbabilityMeasure μ] {f : Plane → ℝ}

theorem Interior.mass (hf : Interior μ f) : (∫ y, f y) = 1 := by
  have hi := hf.smooth.continuous.integrable_of_hasCompactSupport (μ := volume) hf.compact
  have he := congrArg (fun m : Measure Plane => m Set.univ) hf.law
  simp only [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,Set.preimage_univ,
    measure_univ,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hf.nonneg)] at he
  have hh := congrArg ENNReal.toReal he.symm
  rwa [ENNReal.toReal_one,ENNReal.toReal_ofReal (integral_nonneg hf.nonneg)] at hh

theorem interior_approximation {ε : ℝ} (he : 0 < ε) :
    ∃ (σ : Measure Box) (g : Plane → ℝ), IsProbabilityMeasure σ ∧
      Interior σ g ∧ J σ ≠ ⊤ ∧ (J σ).toReal < minimumEnergy.toReal + ε := by
  obtain ⟨m,hm,_,hmin,_⟩ := energy_minimizer
  obtain ⟨r,hr,hu,ha⟩ := perturb_near_minimum hmin he
  let κ := bumpKernel hu
  refine ⟨perturb hr m κ.noise,κ.averageAt m,inferInstance,?_,ha _ inferInstance⟩
  exact ⟨κ.average_nonneg m,κ.average_smooth m,κ.average_compact m hr,
    κ.average_interior m hr hu,κ.density_eq hr hu m⟩

def interiorEnergies : Set ENNReal :=
  {e | ∃ (σ : Measure Box) (g : Plane → ℝ), IsProbabilityMeasure σ ∧ Interior σ g ∧ J σ = e}

theorem interior_infimum : sInf interiorEnergies = minimumEnergy := by
  have hl : minimumEnergy ≤ sInf interiorEnergies := by
    apply le_sInf
    rintro _ ⟨σ,_,hσ,_,rfl⟩
    exact sInf_le (show J σ ∈ energies from ⟨σ,hσ,rfl⟩)
  refine le_antisymm ?_ hl
  obtain ⟨σ,g,hσ,hi,hf,_⟩ := interior_approximation zero_lt_one
  have hu : sInf interiorEnergies ≤ J σ := sInf_le ⟨σ,g,hσ,hi,rfl⟩
  have hs := ne_of_lt (hu.trans_lt (lt_top_iff_ne_top.mpr hf))
  have hm := ne_of_lt (hl.trans_lt (lt_top_iff_ne_top.mpr hs))
  apply (ENNReal.toReal_le_toReal hs hm).mp
  by_contra! h
  obtain ⟨ν,f,hν,hr,hfin,hgap⟩ :=
    interior_approximation (sub_pos.mpr h)
  have hv : sInf interiorEnergies ≤ J ν := sInf_le ⟨ν,f,hν,hr,rfl⟩
  linarith [(ENNReal.toReal_le_toReal hs hfin).mpr hv]

end
end RandomGrid.Directions
