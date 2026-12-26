import ProductComparison

/-! A pairwise error exponent for any finite family of decreasing observables. -/
namespace Conditioning.Decouple
open Finset Real
noncomputable section

variable {α : Type*} [DecidableEq α] {v D S T : Finset α} {x y : α} {p : ℝ}
variable {f g : Finset α → ℝ}

variable {ι : Type*} [DecidableEq ι]
variable {F G : α → Finset (Finset α)}

theorem support_of_loss (hf : ∀ s, 0 ≤ f s)
    (h : ∀ x s, put x f s < f s → ∃ U ∈ F x, U ⊆ s) : Supports f F := by
  intro x s
  by_cases hl : put x f s < f s
  · obtain ⟨U,hU,hs⟩ := h x s hl
    refine (sub_le_self _ (show 0 ≤ put x f s from hf _)).trans ?_
    have hh := single_le_sum (f := fun V => mark V f s)
      (fun _ _ => mark_nonneg hf _ _) hU
    simpa only [mark,if_pos hs] using hh
  · exact (sub_nonpos.mpr (not_lt.mp hl)).trans
      (sum_nonneg fun _ _ => mark_nonneg hf _ _)

theorem support_witness (hF : Supports f F) (hl : put x f S < f S) :
    ∃ U ∈ F x, U ⊆ S := by
  by_contra! he
  have h := hF x S
  rw [sum_eq_zero (fun U hU => show mark U f S = 0 from if_neg (he _ hU))] at h
  exact (not_lt.mpr (sub_nonpos.mp h)) hl

def bundle (I : Finset ι) (W : ι → α → Finset (Finset α)) (x : α) :=
  I.biUnion fun i => W i x

omit [DecidableEq ι] in
theorem prod_support (I : Finset ι) {a : ι → Finset α → ℝ} {W : ι → α → Finset (Finset α)}
    (ha : ∀ i ∈ I, ∀ s, 0 ≤ a i s) (hW : ∀ i ∈ I, Supports (a i) (W i)) :
    Supports (fun s => ∏ i ∈ I, a i s) (bundle I W) := by
  apply support_of_loss (fun s => prod_nonneg fun i hi => ha i hi s)
  intro x s hl
  have he : ∃ i ∈ I, put x (a i) s < a i s := by
    by_contra! hn
    exact (not_lt.mpr (prod_le_prod (fun i hi => ha i hi s) hn)) hl
  obtain ⟨i,hi,he⟩ := he
  obtain ⟨U,hU,hs⟩ := support_witness (hW i hi) he
  exact ⟨U,mem_biUnion.mpr ⟨i,hi,hU⟩,hs⟩

theorem sum_cover {β : Type*} [DecidableEq β] (I : Finset ι) (W : ι → Finset β)
    (u : β → ℝ) (hu : ∀ z, 0 ≤ u z) :
    (∑ z ∈ I.biUnion W, u z) ≤ ∑ i ∈ I, ∑ z ∈ W i, u z := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [biUnion_insert,sum_insert hi]
    have he : (∑ z ∈ W i ∪ I.biUnion W, u z) + (∑ z ∈ W i ∩ I.biUnion W, u z) =
        (∑ z ∈ W i, u z) + ∑ z ∈ I.biUnion W, u z := sum_union_inter
    have hn : 0 ≤ ∑ z ∈ W i ∩ I.biUnion W, u z := sum_nonneg fun _ _ => hu _
    linarith

theorem budget_bundle (hp : 0 ≤ p) (hu : p < 1) (v : Finset α) (I : Finset ι)
    (F : α → Finset (Finset α)) (W : ι → α → Finset (Finset α)) :
    budget p v F (bundle I W) ≤ ∑ i ∈ I, budget p v F (W i) := by
  unfold budget loadAt bundle
  rw [sum_comm (s := I)]
  apply sum_le_sum
  intro x _
  rw [← mul_sum,sum_comm (s := I)]
  have := sub_pos.mpr hu
  refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by positivity)
  exact fun U _ => sum_cover _ _ _ (fun _ => by positivity)

theorem budget_symm (p : ℝ) (v : Finset α) (F G : α → Finset (Finset α)) :
    budget p v F G = budget p v G F := by
  apply sum_congr rfl
  intro x _
  unfold loadAt
  rw [sum_comm]
  exact congrArg (_ * ·) (sum_congr rfl (fun U _ => sum_congr rfl (fun V _ => by rw [union_comm])))

def pairSum (I : Finset ι) (b : ι → ι → ℝ) :=
  (∑ i ∈ I, ∑ j ∈ I.erase i, b i j)/2

theorem pair_insert {i : ι} {I : Finset ι} (hi : i ∉ I)
    {b : ι → ι → ℝ} (hb : ∀ j, b j i = b i j) :
    pairSum (insert i I) b = (∑ j ∈ I, b i j) + pairSum I b := by
  have he : (∑ j ∈ I, ∑ k ∈ (insert i I).erase j, b j k) =
      ∑ j ∈ I, (b i j + ∑ k ∈ I.erase j, b j k) := by
    apply sum_congr rfl
    intro j hj
    have hn : i ≠ j := by rintro rfl; contradiction
    rw [erase_insert_of_ne hn,sum_insert (by simp [hi]),hb]
  rw [pairSum,pairSum,sum_insert hi,erase_insert hi,he,sum_add_distrib]
  ring

def totalCost (p : ℝ) (v : Finset α) (I : Finset ι) (W : ι → α → Finset (Finset α)) :=
  pairSum I fun i j => budget p v (W i) (W j)

theorem compare_many (v : Finset α) (I : Finset ι) (hp : 0 ≤ p) (hu : p < 1)
    {a : ι → Finset α → ℝ} {W : ι → α → Finset (Finset α)}
    (ha : ∀ i ∈ I, ∀ s, 0 ≤ a i s) (hm : ∀ i ∈ I, Antitone (a i))
    (hW : ∀ i ∈ I, Supports (a i) (W i)) :
    (∏ i ∈ I, avg p v (a i)) ≤ avg p v (fun s => ∏ i ∈ I, a i s) ∧
    avg p v (fun s => ∏ i ∈ I, a i s) ≤
      Real.exp (totalCost p v I W) * ∏ i ∈ I, avg p v (a i) := by
  have hpos (i : ι) (hi : i ∈ I) : 0 ≤ avg p v (a i) := by
    rw [← avg_const p 0 v]
    exact avg_mono hp hu.le fun _ _ => ha i hi _
  induction I using Finset.induction_on with
  | empty => simp [totalCost,pairSum,avg_const]
  | @insert i I hi ih =>
    have h₁ := mem_insert_self i I
    have h₂ (j : ι) (hj : j ∈ I) : j ∈ insert i I := mem_insert_of_mem hj
    have h₃ := fun j hj => ha j (h₂ j hj)
    have h₄ := fun j hj => hW j (h₂ j hj)
    have h₅ := fun j hj => hm j (h₂ j hj)
    have h₆ := fun j hj => hpos j (h₂ j hj)
    obtain ⟨hl,hr⟩ := ih h₃ h₅ h₄ h₆
    have h := compare v hp hu (ha i h₁)
      (fun s => prod_nonneg fun j hj => h₃ j hj s) (hm i h₁)
      (fun _ _ hs => prod_le_prod (fun j hj => h₃ j hj _) (fun j hj => h₅ j hj hs))
      (hW i h₁) (prod_support I h₃ h₄)
    simp_rw [prod_insert hi]
    refine ⟨(mul_le_mul_of_nonneg_left hl (hpos i h₁)).trans h.1, h.2.trans ?_⟩
    unfold totalCost
    rw [pair_insert hi (fun _ => budget_symm ..),Real.exp_add]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr (hpos i h₁))
      (Real.exp_pos _).le).trans ?_
    rw [mul_left_comm (avg p v (a i)),← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (budget_bundle hp hu v I (W i) W))
        (Real.exp_pos _).le) (mul_nonneg (hpos i h₁) (prod_nonneg h₆))

end
end Conditioning.Decouple
