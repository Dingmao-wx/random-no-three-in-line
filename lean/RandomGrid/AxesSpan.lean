import RandomGrid.AllAxes

/-! The four charts, including their endpoints, cover all linear forms. -/
namespace RandomGrid.Directions
open Real MeasureTheory
noncomputable section

def linear (u v : ℝ) (x : ℝ × ℝ) := u*x.1+v*x.2

theorem axis_positive {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (m : Bool) :
    ∃ (a : Axis) (r : ℝ), ∀ x : ℝ × ℝ,
      linear u ((if m then -1 else 1)*v) x = r*ray a.1 x a.2 := by
  by_cases h : u+v = 0
  · have hu' : u = 0 := by linarith
    have hv' : v = 0 := by linarith
    exact ⟨((false,m),⟨0,by norm_num⟩),0,by simp [linear,hu',hv']⟩
  have hp : 0 < u+v := lt_of_le_of_ne (add_nonneg hu hv) (Ne.symm h)
  rcases le_total v u with hl|hl
  · have hh : v/(u+v) ∈ Set.Icc (0:ℝ) (1/2) :=
      ⟨div_nonneg hv hp.le,(div_le_iff₀ hp).mpr (by linarith)⟩
    refine ⟨((false,m),⟨_,hh⟩),u+v,fun x => ?_⟩
    simp only [linear,ray,form,Bool.false_eq_true,if_false]
    field_simp
  · have hh : u/(u+v) ∈ Set.Icc (0:ℝ) (1/2) :=
      ⟨div_nonneg hu hp.le,(div_le_iff₀ hp).mpr (by linarith)⟩
    refine ⟨((true,m),⟨_,hh⟩),u+v,fun x => ?_⟩
    simp only [linear,ray,form,if_true]
    field_simp

theorem axes_span (u v : ℝ) :
    ∃ (a : Axis) (r : ℝ), ∀ x : ℝ × ℝ, linear u v x = r*ray a.1 x a.2 := by
  rcases le_total 0 u with hu|hu <;> rcases le_total 0 v with hv|hv
  · simpa using axis_positive hu hv false
  · simpa using axis_positive hu (neg_nonneg.mpr hv) true
  · obtain ⟨a,r,he⟩ := axis_positive (neg_nonneg.mpr hu) hv true
    refine ⟨a,-r,fun x => ?_⟩
    specialize he x
    simp only [linear,if_true] at he
    unfold linear
    linarith
  · obtain ⟨a,r,he⟩ := axis_positive (neg_nonneg.mpr hu) (neg_nonneg.mpr hv) false
    refine ⟨a,-r,fun x => ?_⟩
    specialize he x
    simp only [linear,Bool.false_eq_true,if_false] at he
    unfold linear
    linarith

variable {μ ν : Measure Box} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem linear_integrals (he : rho μ = rho ν) (u v : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ x : Box, g (linear u v x) ∂μ) = ∫ x : Box, g (linear u v x) ∂ν := by
  obtain ⟨a,r,hh⟩ := axes_span u v
  simp_rw [hh]
  exact all_axes he (f := fun z => g (r*z.val)) (by fun_prop) a

end
end RandomGrid.Directions
