import RandomGrid.ColourCost

/-! Extend a permutation-invariant terminal law to all prefixes. -/
namespace RandomGrid.Tagged
open Finset Real
noncomputable section
variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {k : ℕ}

theorem mem_words {a : List ι} :
    a ∈ words s k ↔ a.length = k ∧ ∀ x ∈ a, x ∈ s := by
  induction k generalizing a with
  | zero => cases a <;> simp [words]
  | succ k ih =>
    constructor
    · intro ha
      rw [words] at ha
      obtain ⟨⟨b,x⟩,hb,rfl⟩ := mem_image.mp ha
      obtain ⟨hl,hm⟩ := ih.mp (mem_product.mp hb).1
      simp [hl,(mem_product.mp hb).2]; exact hm
    · intro h
      cases a with
      | nil => simp at h
      | cons x a =>
        simp only [List.length_cons,Nat.succ.injEq,List.forall_mem_cons] at h
        exact cons_word (ih.mpr ⟨h.1,h.2.2⟩) h.2.1

structure SymmetricLaw (s : Finset ι) (k : ℕ) where
  prob : List ι → ℝ
  nn : ∀ a, 0 ≤ prob a
  total : ∑ a ∈ words s k, prob a = 1
  perm : ∀ a b, a.Perm b → prob a = prob b

namespace SymmetricLaw
variable (P : SymmetricLaw s k)

def marginal (a : List ι) := ∑ b ∈ words s (k-a.length), P.prob (b++a)

theorem children {i : ℕ} (hi : i < k) {a : List ι} (ha : a ∈ words s i) :
    ∑ x ∈ s, P.marginal (x::a) = P.marginal a := by
  simp only [marginal,List.length_cons,word_length ha]
  conv_rhs => rw [show k-i = (k-(i+1))+1 by omega,word_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro x _
  apply P.perm
  simpa only [List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using
    (List.perm_append_comm (l₁ := b) (l₂ := [x])).append_right a

def toPrefix : PrefixLaw s k where
  mass := P.marginal
  root := by simpa [marginal] using P.total
  nn := fun a => sum_nonneg fun _ _ => P.nn _
  children := fun _ hi _ ha => P.children hi ha
  swap := by
    intro i _ a _ x _ y _
    unfold marginal
    apply sum_congr rfl
    intro b _
    exact P.perm _ _ ((List.Perm.swap x y a).append_left b)

theorem leaf {a : List ι} (ha : a ∈ words s k) : P.toPrefix.mass a = P.prob a := by
  simp [toPrefix,marginal,word_length ha,words]

theorem entropy_eq : P.toPrefix.entropy k = ∑ a ∈ words s k, entropyTerm (P.prob a) :=
  sum_congr rfl (fun _ ha => congrArg entropyTerm (P.leaf ha))

theorem expect_eq (F : List ι → ℝ) :
    P.toPrefix.expect k F = ∑ a ∈ words s k, P.prob a * F a :=
  sum_congr rfl (fun a ha => congrArg (fun z => z * F a) (P.leaf ha))

end SymmetricLaw
end
end RandomGrid.Tagged
