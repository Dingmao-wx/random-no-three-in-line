import BernCoupling

/-! Two prescribed witnesses under a partly resampled Bernoulli law. -/
namespace Conditioning.Decouple
open Finset Real
noncomputable section

variable {α : Type*} [DecidableEq α] {v D S T : Finset α} {x y : α} {p : ℝ}
variable {f g : Finset α → ℝ}

def mark (S : Finset α) (f : Finset α → ℝ) (s : Finset α) := if S ⊆ s then f s else 0

theorem mark_nonneg (hf : ∀ s, 0 ≤ f s) (S s : Finset α) : 0 ≤ mark S f s := by
  unfold mark
  split <;> simp [hf]

theorem mark_insert (x : α) (S : Finset α) (f : Finset α → ℝ) :
    mark (insert x S) f = mark {x} (mark S f) := by
  funext s
  simp only [mark,insert_subset_iff,singleton_subset_iff,ite_and]

theorem mark_zero (hx : x ∉ v) (p : ℝ) (D : Finset α) (f g : Finset α → ℝ) :
    joint p v D (mark {x} f) g = 0 := by
  rw [joint_sum]
  refine sum_eq_zero fun s hs => ?_
  have h : x ∉ s := fun he => hx (mem_powerset.mp hs he)
  simp [mark,h]

theorem mark_put (x : α) (f : Finset α → ℝ) : put x (mark {x} f) = put x f := by
  funext s
  simp [mark,put]

theorem one_hit (hp : 0 ≤ p) (hu : p ≤ 1) (hf : ∀ s, 0 ≤ f s) (hg : ∀ s, 0 ≤ g s)
    (hf' : ∀ s, put x f s ≤ f s) (hg' : ∀ s, put x g s ≤ g s) :
    joint p v D (mark {x} f) g ≤ p * joint p v D f g := by
  by_cases h : x ∈ v
  · rw [← insert_erase h]
    let u := v.erase x
    have hx : x ∉ u := not_mem_erase _ _
    have hq := sub_nonneg.mpr hu
    have h₁ : joint p u D (put x f) g ≤ joint p u D f g :=
      joint_le hp hu fun s _ t _ => mul_le_mul_of_nonneg_right (hf' s) (hg t)
    have h₂ : joint p u D (put x f) (put x g) ≤ joint p u D f (put x g) :=
      joint_le hp hu fun s _ t _ => mul_le_mul_of_nonneg_right (hf' s) (hg _)
    have h₃ : joint p u D (put x f) (put x g) ≤ joint p u D f g :=
      joint_le hp hu fun s _ t _ => mul_le_mul (hf' s) (hg' t) (hg _) (hf s)
    by_cases hd : x ∈ D
    · rw [joint_split hx hd,joint_split hx hd,mark_put,mark_zero hx,mark_zero hx]
      have h₄ := add_le_add (mul_le_mul_of_nonneg_left h₁ hq) (mul_le_mul_of_nonneg_left h₂ hp)
      linarith only [mul_le_mul_of_nonneg_left h₄ (mul_nonneg hp hq)]
    · rw [joint_share hx hd,joint_share hx hd,mark_put,mark_zero hx]
      linarith only [mul_le_mul_of_nonneg_left h₃ (mul_nonneg hp hq)]
  · rw [mark_zero h]
    exact mul_nonneg hp (joint_pos hp hu hf hg)

theorem mark_down (hx : x ∉ S) (hf : Antitone f) (s : Finset α) :
    put x (mark S f) s ≤ mark S f s := by
  have he : S ⊆ insert x s ↔ S ⊆ s := by
    refine ⟨fun h y hy => (mem_insert.mp (h hy)).resolve_left ?_,fun h => h.trans (subset_insert ..)⟩
    exact fun h => hx (h ▸ hy)
  unfold put mark
  simp only [he]
  split
  · exact hf (subset_insert ..)
  · exact le_rfl

theorem mark_left (hp : 0 ≤ p) (hu : p ≤ 1) (hf : ∀ s, 0 ≤ f s) (hg : ∀ s, 0 ≤ g s)
    (hf' : Antitone f) (hg' : Antitone g) (h : Disjoint S T) :
    joint p v D (mark S f) (mark T g) ≤ p^S.card * joint p v D f (mark T g) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [show mark ∅ f = f by funext s; simp [mark],card_empty,pow_zero,one_mul]
  | @insert x S hx ih =>
    have hx' := (disjoint_insert_left.mp h).1
    rw [mark_insert,card_insert_of_not_mem hx,pow_succ',mul_assoc]
    exact (one_hit hp hu (mark_nonneg hf S) (mark_nonneg hg T)
      (mark_down hx hf') (mark_down hx' hg')).trans
        (mul_le_mul_of_nonneg_left (ih (disjoint_insert_left.mp h).2) hp)

theorem witness_mass (hp : 0 ≤ p) (hu : p ≤ 1) (hf : ∀ s, 0 ≤ f s) (hg : ∀ s, 0 ≤ g s)
    (hf' : Antitone f) (hg' : Antitone g) (S T : Finset α) :
    joint p v D (mark S f) (mark T g) ≤ p^(S ∪ T).card * joint p v D f g := by
  have h₁ : joint p v D (mark S f) (mark T g) ≤ joint p v D (mark S f) (mark (T \ S) g) := by
    refine joint_le hp hu fun s _ t _ => mul_le_mul_of_nonneg_left ?_ (mark_nonneg hf _ _)
    unfold mark
    split
    · rename_i ht
      rw [if_pos (sdiff_subset.trans ht)]
    · split <;> simp [hg]
  have h₂ : joint p v D g (mark ∅ f) = joint p v D g f := by
    rw [show mark ∅ f = f by funext s; simp [mark]]
  have h₃ := mark_left (v := v) (D := D) hp hu hg hf hg' hf'
    (disjoint_empty_right (T \ S))
  rw [h₂,show mark ∅ f = f by funext s; simp [mark],joint_symm p v D g f] at h₃
  have hh : Disjoint S (T \ S) := disjoint_sdiff_self_right
  refine (h₁.trans (mark_left hp hu hf hg hf' hg' hh)).trans ?_
  rw [joint_symm p v D f (mark (T \ S) g),
    show (S ∪ T).card = S.card + (T \ S).card by
      rw [← card_union_of_disjoint hh]; congr 1; ext; simp,pow_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left h₃ (by positivity)

/-- A loss at x must be explained by a witness already present in the sample. -/
def Supports (f : Finset α → ℝ) (F : α → Finset (Finset α)) :=
  ∀ x s, f s - put x f s ≤ ∑ U ∈ F x, mark U f s

def loadAt (p : ℝ) (F G : Finset (Finset α)) :=
  ∑ U ∈ F, ∑ V ∈ G, p^(U ∪ V).card

theorem joint_finset {β γ : Type*} (p : ℝ) (v D : Finset α)
    (I : Finset β) (J : Finset γ) (a : β → Finset α → ℝ) (b : γ → Finset α → ℝ) :
    joint p v D (fun s => ∑ i ∈ I, a i s) (fun t => ∑ j ∈ J, b j t) =
      ∑ i ∈ I, ∑ j ∈ J, joint p v D (a i) (b j) := by
  simp only [joint_sum]
  simp only [sum_mul_sum]
  simp only [mul_sum]
  -- Move the sample sums outside.
  simp_rw [sum_comm (s := J) (t := v.powerset),sum_comm (s := I) (t := v.powerset)]

variable {F G : α → Finset (Finset α)}

theorem gap_bound (hp : 0 ≤ p) (hu : p ≤ 1) (hf : ∀ s, 0 ≤ f s) (hg : ∀ s, 0 ≤ g s)
    (hf' : Antitone f) (hg' : Antitone g) (hF : Supports f F) (hG : Supports g G) (x : α) :
    joint p v D (fun s => f s - put x f s) (fun s => g s - put x g s) ≤
      loadAt p (F x) (G x) * joint p v D f g := by
  have h₁ (s : Finset α) : 0 ≤ f s - put x f s := sub_nonneg.mpr (hf' (subset_insert ..))
  have h₂ (s : Finset α) : 0 ≤ g s - put x g s := sub_nonneg.mpr (hg' (subset_insert ..))
  refine le_trans (b := joint p v D (fun s => ∑ U ∈ F x, mark U f s)
    (fun s => ∑ V ∈ G x, mark V g s)) ?_ ?_
  · exact joint_le hp hu fun s _ t _ =>
      mul_le_mul (hF x s) (hG x t) (h₂ t) ((h₁ s).trans (hF x s))
  · rw [joint_finset p v D (F x) (G x) (fun U => mark U f) (fun V => mark V g),loadAt,sum_mul]
    apply sum_le_sum
    intro U _
    rw [sum_mul]
    exact sum_le_sum fun V _ => witness_mass hp hu hf hg hf' hg' U V

end
end Conditioning.Decouple
