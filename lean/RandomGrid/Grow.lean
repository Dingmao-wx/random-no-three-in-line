import RandomGrid.Enlarge
import RandomGrid.MarkProduct

/-! The sum over possible one-step extensions of a marked list,
retaining multiplicity even when different choices give the same set. -/
namespace RandomGrid.Scan.Params
open Finset Real
noncomputable section
open scoped Classical
variable {n : ℕ} (c : Params n) (x y : Point n) (F : Finset (Point n))

attribute [local irreducible] options

def grow (f : Finset (Point n) → ℝ) :=
  ∑ i ∈ outside x y \ F, ∑ A ∈ c.options F x y i, ∑ B ∈ c.options F y x i,
    f (enlarge F i A B)

theorem grow_mono {f g : Finset (Point n) → ℝ}
    (h : ∀ i A B, ExtensionOK c x y F i A B → f (enlarge F i A B) ≤ g (enlarge F i A B)) :
    c.grow x y F f ≤ c.grow x y F g := by
  apply sum_le_sum
  intro i hi
  obtain ⟨ho,hf⟩ := mem_sdiff.mp hi
  exact sum_le_sum (fun A ha => sum_le_sum (fun B hb => h i A B ⟨(mem_filter.mp ho).2,hf,ha,hb⟩))

theorem grow_mul (a : ℝ) (f : Finset (Point n) → ℝ) :
    c.grow x y F (fun T => a*f T) = a*c.grow x y F f := by
  simp only [grow,mul_sum]

theorem grow_expect (f : Finset (Point n) → State n → ℝ) :
    c.expect (fun s => c.grow x y F (fun T => f T s)) =
      c.grow x y F (fun T => c.expect (f T)) := by
  simp only [expect,grow,Process.run_sum]

theorem grow_cost (hu : ∀ j, c.u j ≤ (1/2)/(n:ℝ)) (hn : 0 < n)
    {H L : ℕ} (hh : 0 < H) (hl : F.card ≤ L) :
    c.grow x y F (fun T => ∏ j ∈ T, c.u j) ≤
      (∏ j ∈ F, c.u j)*(extension n H (9*(c.E:ℝ)^2+L)/n) := by
  let W := fun T : Finset (Point n) => ∏ j ∈ T, c.u j
  let g := fun i => side (c.temporary F x) (joinDir x i)*side (c.temporary F y) (joinDir y i)
  have hw : 0 ≤ W F := prod_nonneg fun i _ => c.nonneg i
  have hG : (∑ i ∈ outside x y \ F, g i) ≤ extension n H (9*(c.E:ℝ)^2+L) := by
    have hb (z : Point n) : ((c.temporary F z).card:ℝ) ≤ 9*(c.E:ℝ)^2+L := by
      exact_mod_cast (c.temporary_card F z).trans (Nat.add_le_add_left hl (9*c.E^2))
    exact (sum_le_sum_of_subset_of_nonneg sdiff_subset
      (fun _ _ _ => mul_nonneg (side_nn _ _) (side_nn _ _))).trans
        (two_side_bound hn hh x y _ _ (hb x) (hb y))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hG (by positivity)) hw)
  rw [sum_div,mul_sum]
  apply sum_le_sum
  intro i hi
  obtain ⟨ho,hf⟩ := mem_sdiff.mp hi
  have he (A B : Finset (Point n)) (ha : A ∈ c.options F x y i)
      (hb : B ∈ c.options F y x i) :
      W (enlarge F i A B) = W F * c.u i * (W A * W B) := by
    have h : ExtensionOK c x y F i A B := ⟨(mem_filter.mp ho).2,hf,ha,hb⟩
    unfold W
    rw [h.product]
    ring
  have he' : (∑ A ∈ c.options F x y i, ∑ B ∈ c.options F y x i, W (enlarge F i A B)) =
      W F*c.u i*((∑ A ∈ c.options F x y i, W A)*(∑ B ∈ c.options F y x i, W B)) := by
    rw [sum_mul,mul_sum]
    apply sum_congr rfl
    intro A ha
    rw [mul_sum,mul_sum]
    exact sum_congr rfl (fun B hb => he A B ha hb)
  refine le_trans he'.le ?_
  have hb := mul_le_mul (c.options_load F x y i hu) (c.options_load F y x i hu)
    (sum_nonneg (fun T _ => prod_nonneg (fun j _ => c.nonneg j))) (side_nn _ _)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hw
  have hg : 0 ≤ g i := mul_nonneg (side_nn _ _) (side_nn _ _)
  refine (mul_le_mul_of_nonneg_left hb (c.nonneg i)).trans ?_
  have hi' : c.u i ≤ 1/(n:ℝ) := (hu i).trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  exact (mul_le_mul_of_nonneg_right hi' hg).trans_eq (by ring)

end
end RandomGrid.Scan.Params
