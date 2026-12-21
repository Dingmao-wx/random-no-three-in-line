import RandomGrid.TestMix
import RandomGrid.CubeMean

/-! Concavity of the projection payoff under quadratic mixing. -/
namespace RandomGrid.Directions
open Real MeasureTheory Finset
noncomputable section

theorem Regular.integrable {f : ℝ → ℝ} {B K : ℝ} (hf : Regular f B K) :
    IntervalIntegrable f volume 0 (1/2) := by
  have hl : LipschitzOnWith ⟨K,hf.lip⟩ f (Set.Icc (0:ℝ) (1/2)) :=
    LipschitzOnWith.of_dist_le_mul (fun x hx y hy => by
      simpa only [Real.dist_eq] using hf.diff x hx y hy)
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)]
  exact hl.continuousOn

theorem integral_mix_le {f g h : ℝ → ℝ} {a b s t : ℝ} (hst : s ≤ t)
    (hf : IntervalIntegrable f volume s t) (hg : IntervalIntegrable g volume s t)
    (hh : IntervalIntegrable h volume s t)
    (hl : ∀ y ∈ Set.Icc s t, h y ≤ a*f y+b*g y) :
    (∫ y in s..t, h y) ≤ a*(∫ y in s..t, f y) + b*(∫ y in s..t, g y) := by
  have he := intervalIntegral.integral_mono_on hst hh ((hf.const_mul a).add (hg.const_mul b)) hl
  rwa [intervalIntegral.integral_add (hf.const_mul a) (hg.const_mul b),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at he

variable {a b B K C L : ℝ} {T U : Test}

theorem Admissible.penalty_mix (ht : Admissible T B K) (hu : Admissible U C L)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b = 1) :
    penalty (mix a b T U) ≤ a*penalty T + b*penalty U := by
  have hm := ht.mix_test hu ha hb he
  have hh (l : Label) {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) (1/2)) :
      cubeMean (mix a b T U) l y ≤ a*cubeMean T l y + b*cubeMean U l y := by
    have hi := integral_mix_le (a := a) (b := b) (by norm_num) (ht.cube_integrable l hy)
      (hu.cube_integrable l hy) (hm.cube_integrable l hy)
      (fun z hz => rms_cube ha hb he (ht.range l y hy z hz).1 (hu.range l y hy z hz).1)
    unfold cubeMean
    linarith only [hi]
  have hs : ∑ l : Label, integral (cubeMean (mix a b T U) l) ≤
      ∑ l : Label, (a*integral (cubeMean T l)+b*integral (cubeMean U l)) := by
    apply sum_le_sum
    intro l _
    exact integral_mix_le (by norm_num) (ht.cube_regular l).integrable (hu.cube_regular l).integrable
      (hm.cube_regular l).integrable (fun _ hy => hh l hy)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hs
  unfold penalty average
  linarith only [mul_le_mul_of_nonneg_left hs (by unfold constant; positivity : 0 ≤ constant)]

theorem Admissible.potential_mix (ht : Admissible T B K) (hu : Admissible U C L)
    (ha : 0 ≤ a) (hb : 0 ≤ b) {x : ℝ × ℝ} (hx : x ∈ square) :
    potential (mix a b T U) x = a*potential T x + b*potential U x := by
  have hh (l : Label) : integral (traceSq (mix a b T U) x l) =
      a*integral (traceSq T x l)+b*integral (traceSq U x l) := by
    have he : traceSq (mix a b T U) x l = fun y => a*traceSq T x l y+b*traceSq U x l y := by
      funext y
      exact rms_sq ha hb _ _
    rw [he,integral,intervalIntegral.integral_add ((ht.trace hx l).integrable.const_mul a)
      ((hu.trace hx l).integrable.const_mul b),intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    rfl
  unfold potential average
  simp_rw [hh]
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  ring

end
end RandomGrid.Directions
