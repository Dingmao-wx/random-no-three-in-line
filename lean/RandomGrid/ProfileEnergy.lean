import RandomGrid.SliceRegular
import RandomGrid.SliceLaw

/-! The explicit integral formula for the energy in the smooth case. -/
namespace RandomGrid.Directions
open Real MeasureTheory Set Filter
noncomputable section

variable {μ : Measure Box} {f : Plane → ℝ}

theorem Interior.profile_mass (hf : Interior μ f) (s : Screen) :
    sliceMass f s = ENNReal.ofReal (evaluate (profile f) s) := by
  have hc : Continuous (fun w : Height => slice f s.1.1 s.1.2 s.2 w.val) :=
    (hf.slice_continuous s.1.1 s.1.2).comp (continuous_const.prodMk continuous_subtype_val)
  have hi := hc.integrable_of_hasCompactSupport (μ := heights) (HasCompactSupport.of_compactSpace _)
  have hn : 0 ≤ᶠ[ae heights] (fun w : Height => slice f s.1.1 s.1.2 s.2 w.val) :=
    Eventually.of_forall (fun _ => hf.slice_nn _ s.1.2.property _ _)
  rw [sliceMass,← ofReal_integral_eq_lintegral_ofReal hi hn,height_integral]
  rfl

variable [IsProbabilityMeasure μ]

theorem Interior.profile_density (hf : Interior μ f) :
    density μ =ᵐ[xi] evaluate (profile f) := by
  obtain ⟨_,_,ht⟩ := hf.profile_regular
  filter_upwards [hf.planeLaw.derivative] with s hs
  rw [density,hs,hf.profile_mass,ENNReal.toReal_ofReal (ht.eval_range s).1]

theorem Interior.profile_energy (hf : Interior μ f) :
    J μ ≠ ⊤ ∧ (J μ).toReal = average (cubeMean (profile f)) := by
  obtain ⟨_,_,ht⟩ := hf.profile_regular
  have he : (fun s => density μ s ^ 3) =ᵐ[xi] (fun s => evaluate (profile f) s ^ 3) :=
    hf.profile_density.pow_const 3
  have hi := bounded_power (μ := xi) ht.continuous_eval.measurable ht.eval_range 3
  have ha : rho μ ≪ xi := by
    rw [hf.planeLaw.projection]
    exact withDensity_absolutelyContinuous _ _
  have hJ := J_finite.mpr ⟨ha,hi.congr he.symm⟩
  exact ⟨hJ,(J_real hJ).trans ((integral_congr_ae he).trans ht.cubic_integral)⟩

end
end RandomGrid.Directions
