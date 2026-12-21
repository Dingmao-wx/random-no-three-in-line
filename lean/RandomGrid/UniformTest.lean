import RandomGrid.LineCap
import RandomGrid.CollisionBound

/-! A finite bound for the average potential, by testing against the
uniform grid. This does not use an a priori continuum minimizer. -/
namespace RandomGrid.Directions
open Real Finset Tagged Coupling
noncomputable section

variable {n : ℕ} {δ : ℝ}

def lineShare (n : ℕ) (a : PrimitiveLine) :=
  ((PrimitiveLine.points n a).card:ℝ)/(n:ℝ)^2

theorem direction_cap (hn : 0 < n) (hd : 0 < δ) (d : Normal n δ) (i : ℕ) :
    lineShare n (encode ⟨d,i⟩) ≤ 4/(count d:ℝ) := by
  let a := encode (δ := δ) (n := n) ⟨d,i⟩
  have he : a.height = high d :=
    PrimitiveLine.labelled_height (normal_props d).1 (normal_props d).2.1
      (normal_props d).2.2.1 d.1.1 d.1.2 (start d+i)
  have hh : high d ≤ n := by
    have ht := (normal_props d).2.2.2.2
    have hl : (1-2*δ)*logN n ≤ logN n := by nlinarith [mul_nonneg hd.le (logN_nn hn)]
    have hu : (high d:ℝ) ≤ n := (ht.trans (exp_le_exp.mpr hl)).trans_eq (exp_log (by positivity))
    exact_mod_cast hu
  have hs := PrimitiveLine.point_cap_real n a (he.le.trans hh)
  rw [he] at hs
  have hp : (0:ℝ) < high d := by exact_mod_cast high_pos d
  have hq : (low d:ℝ) < high d := by exact_mod_cast (normal_props d).2.1
  have hn' : (0:ℝ) < n := by positivity
  refine (div_le_div_of_nonneg_right hs (sq_nonneg (n:ℝ))).trans ?_
  rw [count,Nat.cast_mul,Nat.cast_add,← div_mul_eq_div_div]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hq.le (sq_nonneg (n:ℝ))]

theorem uniform_test_upper (I : Finset PrimitiveLine) (u : PrimitiveLine → ℝ)
    (hu : ∀ a ∈ I, 0 ≤ u a) :
    (∑ x ∈ grid n, coefficient I (PrimitiveLine.sites n) u (x,false))/(n:ℝ)^2 -
      offset I u 0 ≤ ∑ a ∈ I, (lineShare n a)^3 := by
  unfold coefficient offset
  rw [sum_comm,sum_div,← sum_sub_distrib]
  apply sum_le_sum
  intro a ha
  have hs : (grid n).filter (fun x => (x,false) ∈ PrimitiveLine.sites n a) =
      PrimitiveLine.points n a := by
    ext x
    simp [PrimitiveLine.sites,PrimitiveLine.points,alphabet]
  rw [← sum_filter,hs,sum_const,nsmul_eq_mul]
  refine le_trans (le_of_eq ?_) (cubic_tangent (show 0 ≤ lineShare n a by unfold lineShare; positivity)
    (hu a ha))
  unfold lineShare
  ring

theorem share_sum (hn : 0 < n) (hd : 0 < δ) :
    ∑ a ∈ family n δ, (lineShare n a)^3 ≤
      64/(n:ℝ)^2 * total n δ (fun _ _ => 1) := by
  rw [family,sum_map,indices_sum,← normals_sum,mul_sum]
  apply sum_le_sum
  intro d _
  have hh := high_pos d
  have he := sum_le_sum (s := range (count d)) (fun i _ => pow_le_pow_left₀
    (by unfold lineShare; positivity : 0 ≤ lineShare n (encode ⟨d,i⟩)) (direction_cap hn hd d i) 3)
  refine he.trans ?_
  rw [sum_const,card_range,nsmul_eq_mul,count,Nat.cast_mul,Nat.cast_add]
  exact le_of_eq (by field_simp; ring)

end
end RandomGrid.Directions
