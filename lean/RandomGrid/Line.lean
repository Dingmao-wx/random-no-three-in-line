import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Cubic duality, arithmetic-geometric comparison of the three tags,
and the single-line truncation inequality (11). -/
namespace RandomGrid

theorem cubic_tangent {S u : ℝ} (hs : 0 ≤ S) (hu : 0 ≤ u) :
    3*u^2*S - 2*u^3 ≤ S^3 := by
  nlinarith [mul_nonneg (sq_nonneg (S-u)) (show 0 ≤ S+2*u by linarith)]

theorem cubic_dual {S : ℝ} (hs : 0 ≤ S) :
    IsGreatest {v : ℝ | ∃ u : ℝ, 0 ≤ u ∧ v = 3*u^2*S - 2*u^3} (S^3) := by
  refine ⟨⟨S, hs, by ring⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact cubic_tangent hs hu

theorem tag_geometric {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    3*x*y*z ≤ x^3 + y^3 + z^3 := by
  have h := mul_nonneg (show 0 ≤ x+y+z by linarith)
    (add_nonneg (add_nonneg (sq_nonneg (x-y)) (sq_nonneg (y-z))) (sq_nonneg (z-x)))
  linarith

theorem line_truncation {S P B u T : ℝ}
    (hs : 0 ≤ S) (hp : 0 ≤ P) (hb : 0 ≤ B) (hu : 0 ≤ u) (ht : 0 ≤ T)
    (hm : S^3 - 6*P*S^2 - 3*S*B ≤ T) :
    3*u^2*S - 2*u^3 - 144*(2*P*u^2 + u*B) ≤ T := by
  by_cases h : S ≤ 4*u
  · have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs h 2) hp
    have h₂ := mul_le_mul_of_nonneg_right h hb
    linarith [cubic_tangent hs hu, mul_nonneg hp (sq_nonneg u), mul_nonneg hu hb]
  have h₃ : 0 ≤ S^3 := by positivity
  have h₄ : 0 ≤ u^3 := by positivity
  have h₅ := mul_nonneg hp (sq_nonneg u)
  have h₆ := mul_nonneg hu hb
  have hlarge : 4*u ≤ S := le_of_not_ge h
  by_cases hP : 2*P ≤ S/12
  · by_cases hB : B ≤ S^2/12
    · have h₁ := mul_le_mul_of_nonneg_right hP (sq_nonneg S)
      have h₂ := mul_le_mul_of_nonneg_left hB hs
      have h₇ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hlarge 2) hs
      linarith
    · have h₁ := mul_le_mul_of_nonneg_left (le_of_not_ge hB) hu
      have h₂ := mul_le_mul_of_nonneg_right hlarge (mul_nonneg hu hs)
      linarith [mul_nonneg (sq_nonneg u) hs]
  · have h₁ := mul_le_mul_of_nonneg_right (le_of_not_ge hP) (sq_nonneg u)
    linarith

end RandomGrid
