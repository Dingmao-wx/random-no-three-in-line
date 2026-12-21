import RandomGrid.Dilation
import RandomGrid.LogDefect

/-! Inversion by a contraction on bounded errors. The sum of the
weights of the proper dilations is at most 3/4. -/
namespace RandomGrid.Directions
open Finset Real
noncomputable section

theorem invert (f : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (he : ∀ H : ℕ, 0 < H → |∑ r ∈ Icc 1 H, 1/(r:ℝ)^2 * f (H/r)| ≤ C) :
    ∀ H : ℕ, 0 < H → |f H| ≤ 4*C := by
  intro H
  induction H using Nat.strong_induction_on with
  | h H ih =>
    intro hH
    have hmem : 1 ∈ Icc 1 H := mem_Icc.mpr ⟨le_rfl,hH⟩
    let s := Icc 1 H \ {1}
    have htail : |∑ r ∈ s, 1/(r:ℝ)^2 * f (H/r)| ≤ 3/4 * (4*C) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (zeta_contract _ hmem)
        (by positivity : 0 ≤ 4*C))
      rw [sum_mul]
      apply sum_le_sum
      intro r hr
      obtain ⟨hr',hne⟩ := mem_sdiff.mp hr
      obtain ⟨hp,hq⟩ := mem_Icc.mp hr'
      have hn : r ≠ 1 := by simpa using hne
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1/(r:ℝ)^2)]
      exact mul_le_mul_of_nonneg_left (ih _ (Nat.div_lt_self hH (by omega : 1 < r))
        (Nat.div_pos hq hp)) (by positivity)
    have hh := he H hH
    rw [sum_eq_sum_diff_singleton_add hmem,Nat.div_one,Nat.cast_one,one_pow,div_one,one_mul] at hh
    change |(∑ r ∈ s, 1/(r:ℝ)^2 * f (H/r)) + f H| ≤ C at hh
    rw [abs_le] at hh htail ⊢
    constructor <;> linarith

theorem primitive_error (F : ℝ → ℝ) {A C : ℝ} (hC : 0 ≤ C)
    (he : ∀ H : ℕ, 0 < H → |full F H - logN H * A| ≤ C) :
    ∀ H : ℕ, 0 < H → |prim F H - logN H * (6/π^2*A)| ≤
      4*(C + |6/π^2*A| * defect) := by
  let c := 6/π^2*A
  have hc : π^2/6*c = A := by
    unfold c
    have := pi_pos
    field_simp; ring
  have hd : 0 ≤ defect := le_trans (abs_nonneg _) (log_defect (H := 1) Nat.one_pos)
  apply invert (fun H => prim F H - logN H * c) (by positivity)
  intro H hH
  have heq : (∑ r ∈ Icc 1 H, 1/(r:ℝ)^2*(prim F (H/r) - logN (H/r)*c)) =
      (full F H - logN H*A) + c * (logN H*(π^2/6) -
        ∑ r ∈ Icc 1 H, logN (H/r)*(1/(r:ℝ)^2)) := by
    rw [decompose,← hc]
    simp only [mul_sub,sum_sub_distrib]
    have hh : (∑ r ∈ Icc 1 H, 1/(r:ℝ)^2*(logN (H/r)*c)) =
        c * ∑ r ∈ Icc 1 H, logN (H/r)*(1/(r:ℝ)^2) := by
      rw [mul_sum]
      exact sum_congr rfl (fun _ _ => by ring)
    rw [hh]
    ring
  rw [heq]
  refine (abs_add_le _ _).trans (add_le_add (he H hH) ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (log_defect hH) (abs_nonneg _)

end
end RandomGrid.Directions
