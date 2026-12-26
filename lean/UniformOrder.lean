import SliceLimit
import Mathlib.Data.Fintype.Perm

/-! Rank permutations, prefix samples, and uniform slice averages. -/
namespace Conditioning.Arrival
open Finset Slices
noncomputable section
open scoped Classical
variable {α : Type*} [Fintype α] [DecidableEq α] {i j m : ℕ}


abbrev Ranking (α : Type*) [Fintype α] := α ≃ Fin (Fintype.card α)

def firstSet (σ : Ranking α) (j : ℕ) := univ.filter fun x => (σ x).val < j

def expect (f : Ranking α → ℝ) :=
  (∑ σ, f σ) / (Fintype.card (Ranking α):ℝ)

omit [DecidableEq α] in
theorem prefix_mem {σ : Ranking α} {x : α} : x ∈ firstSet σ j ↔ (σ x).val < j := by
  simp [firstSet]

omit [DecidableEq α] in
theorem prefix_mono (σ : Ranking α) (h : i ≤ j) : firstSet σ i ⊆ firstSet σ j :=
  fun _ hx => prefix_mem.mpr ((prefix_mem.mp hx).trans_le h)

omit [DecidableEq α] in
theorem prefix_card (σ : Ranking α) (hj : j ≤ Fintype.card α) :
    (firstSet σ j).card = j := by
  refine Eq.trans ?_ (card_range j)
  refine card_bij' (fun x _ => (σ x).val)
    (fun k hk => σ.symm ⟨k,(mem_range.mp hk).trans_le hj⟩) ?_ ?_ ?_ ?_
  · exact fun x hx => mem_range.mpr (prefix_mem.mp hx)
  · intro k hk
    rw [prefix_mem,Equiv.apply_symm_apply]
    exact mem_range.mp hk
  · intro x _
    exact σ.symm_apply_apply x
  · intro k _
    simp

theorem transport {S T : Finset α} (he : S.card = T.card) :
    ∃ e : Equiv.Perm α, ∀ x, e x ∈ T ↔ x ∈ S := by
  let f := equivOfCardEq he
  let g : {x // x ∉ S} ≃ {x // x ∉ T} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl,Fintype.card_coe,
      Fintype.card_coe,he])
  refine ⟨Equiv.subtypeCongr f g,fun x => ?_⟩
  by_cases h : x ∈ S
  · simp [Equiv.subtypeCongr,Equiv.sumCompl,h]
  · simpa [Equiv.subtypeCongr,Equiv.sumCompl,h] using (g ⟨x,h⟩).property

def fibre (j : ℕ) (S : Finset α) :=
  (univ : Finset (Ranking α)).filter fun σ => firstSet σ j = S

theorem fibre_card (j : ℕ) {S T : Finset α} (he : S.card = T.card) :
    (fibre j S).card = (fibre j T).card := by
  obtain ⟨e,he⟩ := transport he
  let E : Equiv.Perm (Ranking α) := e.equivCongr (Equiv.refl _)
  have h (σ : Ranking α) (x : α) : e x ∈ firstSet (E σ) j ↔ x ∈ firstSet σ j := by
    simp [prefix_mem,E,Equiv.equivCongr]
  refine card_bij' (fun σ _ => E σ) (fun τ _ => E.symm τ) ?_ ?_
    (fun σ _ => E.symm_apply_apply σ) (fun τ _ => E.apply_symm_apply τ)
  · intro σ hs
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [h,he,(mem_filter.mp hs).2]
  · intro τ ht
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    ext x
    rw [← h,E.apply_symm_apply,(mem_filter.mp ht).2,he]

theorem prefix_average (hj : j ≤ Fintype.card α) (f : Finset α → ℝ) :
    expect (fun σ : Ranking α => f (firstSet σ j)) = slice univ j f := by
  let R := (univ : Finset α).powersetCard j
  let σ₀ := Fintype.equivFin α
  let t : ℝ := (fibre j (firstSet σ₀ j)).card
  have he (g : Finset α → ℝ) : (∑ σ : Ranking α, g (firstSet σ j)) = t * ∑ s ∈ R, g s := by
    have hs : ∀ σ ∈ (univ : Finset (Ranking α)), firstSet σ j ∈ R :=
      fun σ _ => mem_powersetCard.mpr ⟨subset_univ _,prefix_card σ hj⟩
    rw [← sum_fiberwise_of_maps_to hs,mul_sum]
    apply sum_congr rfl
    intro s hs'
    have ht : (fibre j s).card = (fibre j (firstSet σ₀ j)).card :=
      fibre_card j ((mem_powersetCard.mp hs').2.trans (prefix_card σ₀ hj).symm)
    change (∑ σ ∈ fibre j s, g (firstSet σ j)) = t * g s
    rw [← show ((fibre j s).card:ℝ) = t by unfold t; exact_mod_cast ht,← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun σ hσ => by rw [(mem_filter.mp hσ).2]
  have ht := he (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one,R,card_powersetCard,card_univ] at ht
  have hp : (0:ℝ) < Fintype.card (Ranking α) := by
    haveI : Nonempty (Ranking α) := ⟨σ₀⟩
    exact_mod_cast Fintype.card_pos
  have hc : (0:ℝ) < (univ : Finset α).card.choose j := by
    rw [card_univ]; exact_mod_cast Nat.choose_pos hj
  rw [expect,he,slice,div_eq_div_iff hp.ne' hc.ne',ht]
  unfold R
  rw [card_univ]
  ring

end
end Conditioning.Arrival
