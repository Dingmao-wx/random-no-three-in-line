import RandomGrid.Repeated
import RandomGrid.CubeTotal

/-! Removing coincidences in the nonexceptional directions. -/
namespace RandomGrid.Directions
open Real MeasureTheory Finset Filter
noncomputable section

variable {n : ℕ} {μ : Measure Box} {f : Plane → ℝ} {B K C D : ℝ}

def orderedRowSum (w : Point n → ℝ) (d : Normal n 0) :=
  ∑ k ∈ range (count d), distinctMass w (lineSites d k)

theorem row_repeat (hf : Interior μ f) (ht : Admissible (profile f) B K)
    (hn : 0 < n) (hd : 0 ≤ D) (hc : 0 < C)
    (hw : ∀ x : Point n, weight f x ≤ C/(n:ℝ)^2)
    (hs : ∑ x : Point n, weight f x = 1) (d : Normal n 0)
    (he : ∀ k < count d, |levelMass (weight f) d k - idealMass f d k| ≤ D/(n:ℝ)^2) :
    |cubeTotal (weight f) d - orderedRowSum (weight f) d| ≤
      (3*C*(B+2*D))/((n:ℝ)^2*count d) := by
  rw [cubeTotal,orderedRowSum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun k =>
    (3*(C/(n:ℝ)^2)*((B+2*D)/count d))*levelMass (weight f) d k) ?_).trans ?_)
  · intro k hk
    have hu := (level_upper ht hn hd d (mem_range.mp hk) (he k (mem_range.mp hk))).1
    have hp : 0 ≤ levelMass (weight f) d k := sum_nonneg (fun _ _ => hf.weight_nonneg _)
    refine (repeat_cost hf.weight_nonneg hw (lineSites d k)).trans ?_
    dsimp only
    rw [mul_assoc (3*(C/(n:ℝ)^2))]
    exact mul_le_mul_of_nonneg_left (by rw [sq]; exact mul_le_mul_of_nonneg_right hu hp) (by positivity)
  · rw [← mul_sum,mass_sum,hs]
    exact le_of_eq (by ring)

theorem Interior.distinct_directions [IsProbabilityMeasure μ] (hf : Interior μ f) :
    ∃ C : ℝ, ∀ᶠ (n : ℕ) in atTop,
      |(n:ℝ)^2 * (∑ d : Normal n 0, orderedRowSum (weight f) d) -
        6*logN n*constant*(J μ).toReal| ≤ C := by
  obtain ⟨A,ha⟩ := hf.all_cubes
  obtain ⟨C,hc,hw⟩ := hf.weight_cap
  obtain ⟨D,hd,he⟩ := hf.line_estimate
  obtain ⟨B,K,ht⟩ := hf.profile_regular
  have hb := ht.bound
  refine ⟨4*(3*C*(B+2*D))+A,?_⟩
  filter_upwards [ha,hw,he,hf.weight_sum,eventually_gt_atTop 0] with n h h' h'' hs hn
  have hu := sum_remainder hn (D := 3*C*(B+2*D)) (by positivity)
    (U := cubeTotal (weight f)) (V := orderedRowSum (weight f))
    (fun d => row_repeat hf ht hn hd hc h' hs d (h'' d (full_high hn d)))
  rw [abs_sub_comm] at hu
  exact (abs_sub_le _ _ _).trans (add_le_add hu h)

end
end RandomGrid.Directions
