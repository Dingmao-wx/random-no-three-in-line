import PatternComparison

/-! The independent comparison field, with a separate marginal at each site. -/
namespace Conditioning.Pattern
open Finset Factorial Filter Topology
noncomputable section
variable {α : Type*} [DecidableEq α] {S : Finset α} {x : α}
  {g : Finset α → ℝ} {B : ℝ}

variable [Fintype α] {q : α → ℝ}

def fieldWeight (q : α → ℝ) (S : Finset α) :=
  weight q S * weight (fun x => 1-q x) (univ \ S)

theorem field_nn (hq : ∀ x, q x ∈ Set.Icc (0:ℝ) 1) (S : Finset α) :
    0 ≤ fieldWeight q S :=
  mul_nonneg (weight_nn (fun x => (hq x).1) _)
    (weight_nn (fun x => sub_nonneg.mpr (hq x).2) _)

theorem field_expand (q z : α → ℝ) :
    evaluate (fieldWeight q) id (weight z) = ∏ x, (q x * z x + (1-q x)) := by
  rw [prod_add,evaluate]
  apply sum_congr rfl
  intro S _
  simp only [fieldWeight,id_eq,weight,prod_mul_distrib]
  ring

theorem field_total (q : α → ℝ) :
    (∑ s ∈ (univ : Finset α).powerset, fieldWeight q s) = 1 := by
  simpa [evaluate,weight] using field_expand q (fun _ => 1)

theorem field_inclusion (q : α → ℝ) : inclusion (fieldWeight q) id = weight q := by
  funext A
  let V := (univ : Finset α) \ A
  have h : (∏ x ∈ V, (q x + (1-q x))) = 1 := by simp
  rw [prod_add] at h
  rw [inclusion,← mul_one (weight q A),← h,mul_sum]
  refine sum_bij' (fun S _ => S \ A) (fun T _ => A ∪ T) ?_ ?_ ?_ ?_ ?_
  · intro S _
    exact mem_powerset.mpr (sdiff_subset_sdiff (subset_univ _) (Subset.refl _))
  · intro T _
    exact mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),subset_union_left⟩
  · intro S hS
    exact union_sdiff_of_subset (mem_filter.mp hS).2
  · intro T hT
    have ht := mem_powerset.mp hT
    ext x
    have hn : x ∈ T → x ∉ A := fun hx => (mem_sdiff.mp (ht hx)).2
    simp only [mem_sdiff,mem_union]
    tauto
  · intro S hS
    have hs : A ⊆ S := (mem_filter.mp hS).2
    have he : V \ (S \ A) = univ \ S := by
      ext x
      have ha : x ∈ A → x ∈ S := fun hx => hs hx
      simp only [V,mem_sdiff]
      tauto
    rw [he,fieldWeight,weight,weight,weight,← prod_sdiff hs]
    ring

end
end Conditioning.Pattern
