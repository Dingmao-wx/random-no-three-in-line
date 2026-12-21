import RandomGrid.TestField

/-! The angular regularity of the cubic integral of a test. -/
namespace RandomGrid.Directions
open Real Finset MeasureTheory
noncomputable section

def cubeMean (T : Test) : LabelField :=
  fun l y => (∫ z in (-1:ℝ)..1, (T l y z)^3)/2
def penalty (T : Test) := 2*constant*average (cubeMean T)
variable {B K : ℝ} {T : Test}

theorem cube_diff {a b : ℝ} (ha : a ∈ Set.Icc 0 B) (hb : b ∈ Set.Icc 0 B) :
    |a^3-b^3| ≤ 3*B^2*|a-b| := by
  have ha' := ha.1
  have hb' := hb.1
  have hB := ha'.trans ha.2
  rw [show a^3-b^3 = (a^2+a*b+b^2)*(a-b) by ring,abs_mul,abs_of_nonneg
    (by positivity : 0 ≤ a^2+a*b+b^2)]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  linarith [pow_le_pow_left₀ ha' ha.2 2,pow_le_pow_left₀ hb' hb.2 2,
    mul_le_mul ha.2 hb.2 hb' hB]

theorem Admissible.cube_integrable (ht : Admissible T B K) (l : Label)
    {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) (1/2)) :
    IntervalIntegrable (fun z => T l y z ^ 3) volume (-1) 1 := by
  have hl : LipschitzOnWith ⟨K,ht.lip⟩ (T l y) (Set.Icc (-1:ℝ) 1) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx z hz
    simpa only [Real.dist_eq,sub_self,abs_zero,zero_add] using ht.diff l y hy x hx y hy z hz
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  exact hl.continuousOn.pow 3

theorem mean_bound {g : ℝ → ℝ} {C : ℝ}
    (h : ∀ z ∈ Set.Icc (-1:ℝ) 1, |g z| ≤ C) :
    |(∫ z in (-1:ℝ)..1, g z)/2| ≤ C := by
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),← Real.norm_eq_abs,
    div_le_iff₀ (by norm_num : (0:ℝ)<2)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) ?_).trans ?_
  · intro z hz
    rw [Set.uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hz
    rw [Real.norm_eq_abs]
    exact h z ⟨hz.1.le,hz.2⟩
  · norm_num

theorem Admissible.cube_regular (ht : Admissible T B K) (l : Label) :
    Regular (cubeMean T l) (B^3) (3*B^2*K) := by
  have hb := ht.bound
  have hk := ht.lip
  refine ⟨by positivity,by positivity,?_,?_⟩
  · intro y hy
    apply mean_bound
    intro z hz
    have hh := ht.range l y hy z hz
    rw [abs_pow,abs_of_nonneg hh.1]
    exact pow_le_pow_left₀ hh.1 hh.2 _
  · intro y hy u hu
    rw [cubeMean,cubeMean,← sub_div,← intervalIntegral.integral_sub
      (ht.cube_integrable l hy) (ht.cube_integrable l hu)]
    apply mean_bound
    intro z hz
    have hh := ht.diff l y hy z hz u hu z hz
    rw [sub_self,abs_zero,add_zero] at hh
    rw [mul_assoc (3*B^2)]
    exact (cube_diff (ht.range l y hy z hz) (ht.range l u hu z hz)).trans
      (mul_le_mul_of_nonneg_left hh (by positivity))

end
end RandomGrid.Directions
