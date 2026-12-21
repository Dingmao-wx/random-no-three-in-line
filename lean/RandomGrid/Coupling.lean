import RandomGrid.Plan

/-! Lemma 5 of RandomGridOverlap.tex. We build a finite sample space and
verify both conditional marginals against every real-valued test function. -/
namespace RandomGrid.Coupling
open Finset Real
noncomputable section

def budget (u P Q : ℝ) := -log P / (u-1) + 3 * exp (-u) * (-log Q)

theorem charge {p q P Q u : ℝ} {t v : Bool → ℝ}
    (hp : Split p t P) (hq : Split q v Q)
    (hu : 2 ≤ u) (hsep : exp (2*u)*p ≤ q)
    (J : BitJoint (posterior p t P) (posterior q v Q))
    (f : Bool → Bool → ℝ)
    (hf : ∀ a b, 0 < J.w a b → f a b ≤ budget u (t a) (v b) + miss a b) :
    (∑ a, ∑ b, J.w a b * f a b) ≤ budget u P Q := by
  refine le_trans (J.estimate f (fun a => -log (t a) / (u-1))
    (fun b => 3 * exp (-u) * (-log (v b))) hf) ?_
  have h := mismatch hp hq hu hsep
  have he : (∑ a : Bool, posterior p t P a * (-log (t a) / (u-1))) +
      (∑ b : Bool, posterior q v Q b * (3 * exp (-u) * (-log (v b)))) +
      (gap p t P / (u-1) + 3 * exp (-u) * gap q v Q) = budget u P Q := by
    simp only [budget, gap, Fintype.sum_bool, div_eq_mul_inv]
    ring
  exact (add_le_add le_rfl h).trans_eq he

variable {V : Type*} [DecidableEq V]

structure Coupled (K : Plan V) (S : Finset V) (p q : V → ℝ)
    (A B : Finset V → Prop) (u : ℝ) : Prop where
  support : Supported K S A B
  left : ∀ f : Finset V → ℝ, K.eval (fun X _ => f X) = cond p S A f
  right : ∀ f : Finset V → ℝ, K.eval (fun _ Y => f Y) = cond q S B f
  bound : K.eval loss ≤ budget u (mass p S A) (mass q S B)

theorem push_subset {S X : Finset V} (i : V) (a : Bool) (hx : X ⊆ S) :
    push i a X ⊆ insert i S := by
  cases a
  · exact hx.trans (subset_insert i S)
  · change insert i X ⊆ insert i S
    exact insert_subset (mem_insert_self _ _) (hx.trans (subset_insert i S))

theorem combine_step {S : Finset V} {i : V} (hi : i ∉ S) {p q : V → ℝ}
    (hp : ∀ j ∈ insert i S, p j ∈ Set.Icc (0:ℝ) 1)
    (hq : ∀ j ∈ insert i S, q j ∈ Set.Icc (0:ℝ) 1)
    {A B : Finset V → Prop} (hA : 0 < mass p (insert i S) A)
    (hB : 0 < mass q (insert i S) B) {u : ℝ} (hu : 2 ≤ u)
    (hsep : exp (2*u)*p i ≤ q i)
    (K : Bool → Bool → Plan V)
    (hK : ∀ a b, 0 < child p S i A a → 0 < child q S i B b →
      Coupled (K a b) S p q (A ∘ push i a) (B ∘ push i b) u) :
    ∃ L, Coupled L (insert i S) p q A B u := by
  have hs := split_insert hi hp hA
  have ht := split_insert hi hq hB
  let J := commonBits hs.post_nn ht.post_nn hs.post_sum ht.post_sum
  have good (a b : Bool) (hab : 0 < J.w a b) :=
    hK a b (hs.positive_branch (J.active hab).1) (ht.positive_branch (J.active hab).2)
  refine ⟨combine i J K, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a,b,j⟩ hj
    change 0 < J.w a b * (K a b).w j at hj
    have h₁ : 0 < J.w a b := pos_of_mul_pos_left hj ((K a b).nn j)
    have h₂ : 0 < (K a b).w j := pos_of_mul_pos_right hj (J.nn a b)
    obtain ⟨hx, hy, ha, hb⟩ := (good a b h₁).support j h₂
    exact ⟨push_subset i a hx, push_subset i b hy, ha, hb⟩
  · intro f
    rw [combine_eval, cond_insert hi (fun j hj => hp j (mem_insert_of_mem hj))]
    exact J.left _ _ (fun a b hab => (good a b hab).left (f ∘ push i a))
  · intro f
    rw [combine_eval, cond_insert hi (fun j hj => hq j (mem_insert_of_mem hj))]
    exact J.right _ _ (fun a b hab => (good a b hab).right (f ∘ push i b))
  · rw [combine_eval]
    apply charge hs ht hu hsep J
    intro a b hab
    have hc := good a b hab
    rw [eval_push hc.support hi]
    exact add_le_add hc.bound le_rfl

theorem empty_mass (p : V → ℝ) (A : Finset V → Prop)
    (h : 0 < mass p ∅ A) :
    A ∅ ∧ mass p ∅ A = 1 ∧ ∀ f, cond p ∅ A f = f ∅ := by
  classical
  by_cases ha : A ∅
  · simp [ha, cond, mass, integral, weight]
  · simp [ha, mass, integral] at h

/-- Lemma 5, using the equivalent separation hypothesis exp(2u) pᵢ ≤ qᵢ.
No division by a zero branch mass is needed. -/
theorem conditional_coupling (S : Finset V) (p q : V → ℝ) {u : ℝ} (hu : 2 ≤ u)
    (hp : ∀ j ∈ S, p j ∈ Set.Icc (0:ℝ) 1)
    (hq : ∀ j ∈ S, q j ∈ Set.Icc (0:ℝ) 1)
    (hsep : ∀ j ∈ S, exp (2*u)*p j ≤ q j)
    (A B : Finset V → Prop) (hA : 0 < mass p S A) (hB : 0 < mass q S B) :
    ∃ K, Coupled K S p q A B u := by
  classical
  induction S using Finset.induction_on generalizing A B with
  | empty =>
    obtain ⟨ha, hea, hfa⟩ := empty_mass p A hA
    obtain ⟨hb, heb, hfb⟩ := empty_mass q B hB
    refine ⟨Plan.empty V, ?_, ?_, ?_, ?_⟩
    · intro j _
      exact ⟨Subset.refl _, Subset.refl _, ha, hb⟩
    · intro f
      rw [hfa]
      simp [Plan.empty, Plan.eval]
    · intro f
      rw [hfb]
      simp [Plan.empty, Plan.eval]
    · simp [hea, heb, Plan.eval, Plan.empty, loss, budget]
  | @insert i S hi ih =>
    have aux (a b : Bool) : ∃ K : Plan V, 0 < child p S i A a → 0 < child q S i B b →
        Coupled K S p q (A ∘ push i a) (B ∘ push i b) u := by
      by_cases ha : 0 < child p S i A a
      · by_cases hb : 0 < child q S i B b
        · obtain ⟨K,hK⟩ := ih (fun j hj => hp j (mem_insert_of_mem hj))
            (fun j hj => hq j (mem_insert_of_mem hj))
            (fun j hj => hsep j (mem_insert_of_mem hj)) _ _ ha hb
          exact ⟨K, fun _ _ => hK⟩
        · exact ⟨Plan.empty V, fun _ h => (hb h).elim⟩
      · exact ⟨Plan.empty V, fun h => (ha h).elim⟩
    choose K hK using aux
    exact combine_step hi hp hq hA hB hu (hsep i (mem_insert_self _ _)) K hK

end
end RandomGrid.Coupling
