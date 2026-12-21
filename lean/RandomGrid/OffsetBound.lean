import RandomGrid.LevelSum
import RandomGrid.Assign
import RandomGrid.InverseCount

/-! Summing the cubic offset of the discrete tests. -/
namespace RandomGrid.Directions
open Real Finset Tagged
noncomputable section
variable {n : ℕ} {δ B K : ℝ} {T : Test}

theorem Admissible.cube_row (ht : Admissible T B K) (hn : 0 < n) (d : Normal n δ) :
    (∑ i ∈ Finset.range (count d), 2*(value T ⟨d,i⟩)^3) ≤
      2/(n:ℝ)^2 * (cubeMean T d.1 (slopeY d) / ((high d:ℝ)+low d)^2) +
      (12*B^2*K) * (1/(count d:ℝ)^3) := by
  have hp := count_pos hn d
  have hh := high_pos d
  have he := (abs_le.mp (ht.level_sum (j := low d) hn hh d.1 (base d).a (base d).b
    (slope_range d))).2
  change (∑ i ∈ Finset.range (count d), T d.1 (slopeY d) (location d i)^3) -
    (count d:ℝ)*cubeMean T d.1 (slopeY d) ≤ _ at he
  have hv := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp he)
    (by positivity : 0 ≤ 2/(count d:ℝ)^3)
  refine le_trans (le_of_eq ?_) (hv.trans (le_of_eq ?_))
  · rw [mul_sum]
    apply sum_congr rfl
    intro i _
    simp only [value,div_pow]
    ring
  · unfold count
    push_cast
    field_simp
    ring

theorem Admissible.offset_sum (ht : Admissible T B K) (hn : 0 < n) (hd : 0 < δ) :
    offset (family n δ) (assign n δ T) 0 ≤
      2/(n:ℝ)^2 * total n δ (cubeMean T) + (48*B^2*K)/(n:ℝ)^2 := by
  have hk := ht.lip
  have he := sum_le_sum (s := univ) (fun d _ => ht.cube_row hn (δ := δ) d)
  rw [sum_add_distrib,← mul_sum,← mul_sum,normals_sum] at he
  simp only [offset,mul_zero,zero_mul,add_zero]
  rw [family_sum T (fun _ u => 2*u^3)]
  refine he.trans (add_le_add_left ?_ _)
  refine (mul_le_mul_of_nonneg_left (inv_cubes hn hd) (by positivity : 0 ≤ 12*B^2*K)).trans ?_
  exact le_of_eq (by ring)

def offsetError (B K : ℝ) :=
  16*(directionBound (B^3) (3*B^2*K) + 6/π^2*B^3) + 48*B^2*K

theorem Admissible.offset_error (ht : Admissible T B K) (hn : 0 < n)
    (hd : 0 < δ) (hu : δ < 1/4) :
    offset (family n δ) (assign n δ T) 0 ≤
      unitCost n * (1-3*δ) * penalty T + offsetError B K/(n:ℝ)^2 := by
  have hh := (abs_le.mp (four_labels ht.cube_regular hn hd hu)).2
  refine (ht.offset_sum hn hd).trans ?_
  have he := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2/(n:ℝ)^2)
  unfold unitCost penalty offsetError
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [he]

end
end RandomGrid.Directions
