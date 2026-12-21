import RandomGrid.InverseCount
import RandomGrid.Assign
import RandomGrid.Pointwise

/-! Uniform test amplitude and the collision budget in the height window. -/
namespace RandomGrid.Directions
open Finset Real Tagged Coupling
noncomputable section
variable {n : ℕ} {δ B K : ℝ} {T : Test}

theorem Admissible.amplitude (ht : Admissible T B K) (hn : 0 < n)
    (d : Normal n δ) {i : ℕ} (hi : i ∈ Finset.range (count d)) :
    value T ⟨d,i⟩ ∈ Set.Icc (0:ℝ) (B/count d) := by
  have hh := node_range (j := low d) hn (high_pos d) (base d).a (base d).b (mem_range.mp hi)
  have hb := ht.range d.1 _ (slope_range d) (location d i) ⟨hh.1,hh.2.le⟩
  exact ⟨div_nonneg hb.1 (by positivity),div_le_div_of_nonneg_right hb.2 (by positivity)⟩

theorem Admissible.assigned (ht : Admissible T B K) (hn : 0 < n)
    (a : PrimitiveLine) (ha : a ∈ family n δ) :
    assign n δ T a ∈ Set.Icc (0:ℝ) (B*(n:ℝ)^(-(1:ℝ)-δ)) := by
  obtain ⟨⟨d,i⟩,hi,rfl⟩ := mem_map.mp ha
  change assign n δ T (encode ⟨d,i⟩) ∈ _
  rw [assign_encode]
  have hb := ht.amplitude hn d (mem_sigma.mp hi).2
  refine ⟨hb.1,hb.2.trans ?_⟩
  have hp : (0:ℝ) < n := by positivity
  have he : B*(n:ℝ)^(-(1:ℝ)-δ) = B/(n*exp (δ*logN n)) := by
    rw [rpow_sub hp,rpow_neg hp.le,rpow_one,rpow_def_of_pos hp δ,logN,
      mul_comm (log (n:ℝ)) δ]
    field_simp
  rw [he,count,Nat.cast_mul,Nat.cast_add]
  exact div_le_div_of_nonneg_left ht.bound (by positivity)
    (mul_le_mul_of_nonneg_left ((normal_props d).2.2.2.1.le.trans
      (le_add_of_nonneg_right (Nat.cast_nonneg _))) hp.le)

theorem Admissible.squares (ht : Admissible T B K) (hn : 0 < n) (d : Normal n δ) :
    ∑ i ∈ Finset.range (count d), (value T ⟨d,i⟩)^2 ≤ B^2 * (1/(count d:ℝ)) := by
  have hp := count_pos hn d
  refine le_trans (sum_le_sum (fun i hi => pow_le_pow_left₀
    (ht.amplitude hn d hi).1 (ht.amplitude hn d hi).2 2)) ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  exact le_of_eq (by field_simp; ring)

theorem Admissible.collision_error (ht : Admissible T B K) (hn : 0 < n) (hd : 0 < δ) :
    collision (family n δ) (assign n δ T) (exp (δ*logN n)/(grid n).card) ≤
      (1152*B^2)/(n:ℝ)^2 := by
  let P := exp (δ*logN n)/((grid n).card:ℝ)
  have hp : 0 ≤ 288*P := by unfold P; positivity
  rw [collision,family_sum T (fun _ t => 288*P*t^2)]
  simp only [← mul_sum]
  have hh := mul_le_mul_of_nonneg_left
    (sum_le_sum (s := univ) (fun d _ => ht.squares hn (δ := δ) d)) hp
  rw [← mul_sum] at hh
  refine hh.trans ?_
  unfold P
  rw [grid_size]
  have he := mul_le_mul_of_nonneg_left (inv_count hn hd) (by positivity : 0 ≤ 288*B^2)
  rw [show 288*(exp (δ*logN n)/(n:ℝ)^2)*(B^2 * ∑ d : Normal n δ, 1/(count d:ℝ)) =
    (288*B^2*((∑ d : Normal n δ, 1/(count d:ℝ))*exp (δ*logN n)))/(n:ℝ)^2 by ring]
  exact div_le_div_of_nonneg_right (by linarith only [he]) (sq_nonneg _)

end
end RandomGrid.Directions
