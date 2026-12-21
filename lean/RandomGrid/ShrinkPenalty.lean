import RandomGrid.ShrinkTest

/-! Cubic penalty under a one-dimensional projected contraction. -/
namespace RandomGrid.Directions
open Real MeasureTheory Filter Finset
noncomputable section

variable {r B K : ℝ} {T : Test}

theorem Admissible.shrink_cube (ht : Admissible T B K) (hr : r ∈ Set.Ioc (0:ℝ) 1)
    (z : Box) (l : Label) {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) (1/2)) :
    cubeMean (shrinkTest r z T) l y ≤ r^2 * cubeMean T l y := by
  let d := (1-r)*ray l z y
  have hp := hr.1
  have h₁ : -1 ≤ r*(-1)+d := (blend_range hr (by norm_num : (-1:ℝ) ∈ Set.Icc (-1:ℝ) 1)
    (ray_mem z.property l hy)).1
  have h₂ : r*1+d ≤ 1 := (blend_range hr (by norm_num : (1:ℝ) ∈ Set.Icc (-1:ℝ) 1)
    (ray_mem z.property l hy)).2
  have hf : 0 ≤ᶠ[ae (volume.restrict (Set.Ioc (-1:ℝ) 1))] (fun t => T l y t ^ 3) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht'
    exact pow_nonneg (ht.range l y hy t ⟨ht'.1.le,ht'.2⟩).1 _
  have hm := intervalIntegral.integral_mono_interval h₁ (by linarith) h₂ hf (ht.cube_integrable l hy)
  unfold cubeMean shrinkTest
  simp only [mul_pow,intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_comp_mul_add (fun t => T l y t ^ 3) hp.ne' d,smul_eq_mul,
    ← mul_assoc,show r^3*r⁻¹ = r^2 by field_simp; ring]
  linarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg r)]

theorem Admissible.shrink_penalty (ht : Admissible T B K) (hr : r ∈ Set.Ioc (0:ℝ) 1)
    (z : Box) : penalty (shrinkTest r z T) ≤ r^2 * penalty T := by
  have hh (l : Label) : integral (cubeMean (shrinkTest r z T) l) ≤ r^2 * integral (cubeMean T l) := by
    rw [integral,integral,← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by norm_num)
      ((ht.shrink hr z).cube_regular l).integrable
      ((ht.cube_regular l).integrable.const_mul _) (fun _ hy => ht.shrink_cube hr z l hy)
  have hs := sum_le_sum (s := univ) (fun l _ => hh l)
  rw [← mul_sum] at hs
  unfold penalty average
  linarith only [mul_le_mul_of_nonneg_left hs constant_pos.le]

theorem Admissible.shrink_payoff (ht : Admissible T B K) (hr : r ∈ Set.Ioc (0:ℝ) 1)
    (z x : Box) : r^2 * payoff T (blend hr z x) ≤ payoff (shrinkTest r z T) x := by
  rw [payoff,payoff,potential_shrink T hr]
  linarith only [ht.shrink_penalty hr z]

end
end RandomGrid.Directions
