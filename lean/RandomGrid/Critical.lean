import RandomGrid.Phase
import RandomGrid.Line
import Mathlib.Tactic.LinearCombination

/-! At the critical point there is no strict derivative bound. The endpoint
comparison instead loses at most s(q-1)², as used for the tilted KL limit. -/
namespace RandomGrid
open Set

theorem critical_bound {γ s q z : ℝ} (hg : 0 ≤ γ) (hs : 0 ≤ s)
    (hc : γ*s^2 = 1) (hq : 1 < q) (hz : z ∈ Icc 0 s) :
    Phi γ s q z ≤ s * (q-1)^2 := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  let w := q ^ (1/3 : ℝ)
  have hw : 1 < w := Real.one_lt_rpow hq (by norm_num)
  have hwq : w ^ 3 = q := cube_root_cube hq0
  rw [Phi_eq_curve _ _ _ hq0]
  change curve γ s w z ≤ _
  have hab := (slopeArg_bounds hw hz).1
  have ht := mul_le_mul_of_nonneg_left (cubic_tangent (hs.trans hab) hs) hg
  have h₁ : curve γ s w z ≤ (s-z)*(w-1)^2*(w+2) := by
    unfold curve slopeArg
    unfold slopeArg at ht
    linear_combination ht + (2*s - 3*(w*s-(w-1)*z)) * hc
  have h₂ : (w-1)^2*(w+2) ≤ (q-1)^2 := by
    rw [← hwq]
    have hh : w+2 ≤ (w^2+w+1)^2 := by
      have h : 1 ≤ w^2 + w + 1 := by nlinarith
      nlinarith [sq_nonneg (w^2+w+1-1)]
    calc
      _ ≤ (w-1)^2 * (w^2+w+1)^2 := mul_le_mul_of_nonneg_left hh (sq_nonneg _)
      _ = _ := by ring
  rw [mul_assoc] at h₁
  exact h₁.trans (mul_le_mul (sub_le_self s hz.1) h₂
    (mul_nonneg (sq_nonneg _) (by linarith)) hs)

end RandomGrid
