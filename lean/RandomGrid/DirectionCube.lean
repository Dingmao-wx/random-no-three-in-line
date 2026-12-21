import RandomGrid.LineEstimate
import RandomGrid.FullWindow

/-! Cubing the line masses and summing in one direction. -/
namespace RandomGrid.Directions
open Real MeasureTheory Finset Filter
noncomputable section

variable {n : ℕ} {f : Plane → ℝ} {B K D : ℝ} {μ : Measure Box}

def cubeTotal (w : Point n → ℝ) (d : Normal n 0) :=
  ∑ k ∈ range (count d), levelMass w d k ^ 3

def expectedCube (f : Plane → ℝ) (d : Normal n 0) :=
  cubeMean (profile f) d.1 (slopeY d) / (count d:ℝ)^2

theorem ideal_cube (ht : Admissible (profile f) B K)
    (hn : 0 < n) (d : Normal n 0) :
    |(∑ k ∈ range (count d), idealMass f d k ^ 3) - expectedCube f d| ≤
      6*B^2*K/((n:ℝ)^2*count d) := by
  have hp : (0:ℝ) < count d := by exact_mod_cast count_pos hn d
  have hh : (n:ℝ) ≤ count d := by exact_mod_cast count_ge d
  have hk := ht.lip
  have hu := ht.level_sum (j := low d) hn (high_pos d) d.1 (base d).a (base d).b (slope_range d)
  have he : expectedCube f d =
      ((count d:ℝ)*cubeMean (profile f) d.1 (slopeY d))/(count d:ℝ)^3 := by
    unfold expectedCube
    field_simp
    ring
  simp only [idealMass,div_pow,← sum_div]
  rw [he,← sub_div,abs_div,abs_of_pos (pow_pos hp 3)]
  refine (div_le_div_of_nonneg_right hu (pow_pos hp 3).le).trans ?_
  rw [show 2*(3*B^2*K) = 6*B^2*K by ring]
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  rw [pow_succ (count d:ℝ) 2]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh 2) hp.le

theorem level_upper (ht : Admissible (profile f) B K)
    (hn : 0 < n) (hd : 0 ≤ D) (d : Normal n 0) {k : ℕ} (hk : k < count d)
    (he : |levelMass (weight f) d k - idealMass f d k| ≤ D/(n:ℝ)^2) :
    levelMass (weight f) d k ≤ (B+2*D)/count d ∧ idealMass f d k ≤ (B+2*D)/count d := by
  have hp : (0:ℝ) < count d := by exact_mod_cast count_pos hn d
  have hu := (ideal_bounds ht hn d hk).2
  have hh : D/(n:ℝ)^2 ≤ 2*D/count d := by
    rw [div_le_div_iff₀ (by positivity) hp]
    exact (mul_le_mul_of_nonneg_left (count_le (full_high hn d)) hd).trans_eq (by ring)
  rw [add_div]
  constructor <;> linarith [(abs_le.mp he).2,show 0 ≤ D/(n:ℝ)^2 by positivity]

theorem cube_error (hf : Interior μ f) (ht : Admissible (profile f) B K)
    (hn : 0 < n) (hd : 0 ≤ D) (d : Normal n 0)
    (he : ∀ k < count d, |levelMass (weight f) d k - idealMass f d k| ≤ D/(n:ℝ)^2) :
    |cubeTotal (weight f) d - expectedCube f d| ≤
      (3*(B+2*D)^2*D+6*B^2*K)/((n:ℝ)^2*count d) := by
  rw [add_div]
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ (ideal_cube ht hn d))
  rw [cubeTotal,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ =>
    3*((B+2*D)/count d)^2*(D/(n:ℝ)^2)) ?_).trans ?_)
  · intro k hk
    have hk' := mem_range.mp hk
    obtain ⟨ha,hb⟩ := level_upper ht hn hd d hk' (he k hk')
    have h₁ : 0 ≤ levelMass (weight f) d k := sum_nonneg (fun _ _ => hf.weight_nonneg _)
    have h₂ := (ideal_bounds ht hn d hk').1
    exact (cube_diff ⟨h₁,ha⟩ ⟨h₂,hb⟩).trans (mul_le_mul_of_nonneg_left (he k hk') (by positivity))
  · rw [sum_const,card_range,nsmul_eq_mul]
    have hp := count_pos hn d
    apply le_of_eq
    field_simp
    ring

end
end RandomGrid.Directions
