import RandomGrid.DirectionCube

/-! Summation over all nonexceptional directions. Errors are bounded
after multiplying by n squared, before dividing by log n. -/
namespace RandomGrid.Directions
open Real MeasureTheory Finset Filter
noncomputable section

variable {n : ℕ} {μ : Measure Box} [IsProbabilityMeasure μ] {f : Plane → ℝ} {B K : ℝ}

theorem sum_expected (hn : 0 < n) (f : Plane → ℝ) :
    (n:ℝ)^2 * (∑ d : Normal n 0, expectedCube f d) = total n 0 (cubeMean (profile f)) := by
  rw [mul_sum,← normals_sum]
  refine sum_congr rfl ?_
  intro d _
  have := high_pos d
  rw [expectedCube,count,Nat.cast_mul,Nat.cast_add]
  field_simp
  ring

theorem sum_remainder (hn : 0 < n) {D : ℝ} (hd : 0 ≤ D)
    {U V : Normal n 0 → ℝ}
    (he : ∀ d, |U d-V d| ≤ D/((n:ℝ)^2*count d)) :
    |(n:ℝ)^2 * (∑ d, U d) - (n:ℝ)^2 * (∑ d, V d)| ≤ 4*D := by
  rw [← mul_sub,← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h := mul_le_mul_of_nonneg_left (full_inverse hn) hd
  rw [mul_sum,mul_comm D 4] at h
  refine le_trans (sum_le_sum ?_) h
  intro d _
  rw [abs_mul,abs_of_nonneg (sq_nonneg (n:ℝ))]
  refine (mul_le_mul_of_nonneg_left (he d) (sq_nonneg _)).trans_eq ?_
  have := count_pos hn d
  field_simp
  ring

theorem Interior.all_cubes (hf : Interior μ f) :
    ∃ C : ℝ, ∀ᶠ (n : ℕ) in atTop,
      |(n:ℝ)^2 * (∑ d : Normal n 0, cubeTotal (weight f) d) -
        6*logN n*constant*(J μ).toReal| ≤ C := by
  obtain ⟨B,K,ht⟩ := hf.profile_regular
  obtain ⟨D,hd,he⟩ := hf.line_estimate
  have hk := ht.lip
  let R := 3*(B+2*D)^2*D+6*B^2*K
  have hr : 0 ≤ R := by unfold R; positivity
  refine ⟨4*R+4*directionBound (B^3) (3*B^2*K),?_⟩
  filter_upwards [he,eventually_gt_atTop 0] with n h hn
  have hs := sum_remainder hn hr (U := cubeTotal (weight f)) (V := expectedCube f)
    (fun d => cube_error hf ht hn hd d (h d (full_high hn d)))
  rw [sum_expected hn] at hs
  rw [hf.profile_energy.2]
  exact (abs_sub_le _ _ _).trans (add_le_add hs (full_labels ht.cube_regular hn))

end
end RandomGrid.Directions
