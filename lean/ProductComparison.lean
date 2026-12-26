import WitnessMass

/-! Multiplicative comparison of decreasing observables under finite product measures. -/
namespace Conditioning.Decouple
open Finset Real
noncomputable section

variable {α : Type*} [DecidableEq α] {v D S T : Finset α} {x y : α} {p : ℝ}
variable {f g : Finset α → ℝ}

variable {F G : α → Finset (Finset α)}

theorem share_ge (hx : x ∉ v) (hd : x ∉ D) (hp : 0 ≤ p) (hu : p ≤ 1)
    (hf : Antitone f) (hg : Antitone g) :
    joint p (insert x v) (insert x D) f g ≤ joint p (insert x v) D f g := by
  rw [← sub_nonneg,joint_gap hx hd]
  exact mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hu))
    (joint_pos hp hu (fun _ => sub_nonneg.mpr (hf (subset_insert ..)))
      (fun _ => sub_nonneg.mpr (hg (subset_insert ..))))

theorem harris (v : Finset α) (hp : 0 ≤ p) (hu : p ≤ 1) (hf : Antitone f) (hg : Antitone g) :
    avg p v f * avg p v g ≤ avg p v (fun s => f s * g s) := by
  have h (D : Finset α) (hs : D ⊆ v) : joint p v D f g ≤ joint p v ∅ f g := by
    induction D using Finset.induction_on with
    | empty => exact le_rfl
    | @insert x D hd ih =>
      obtain ⟨hx,hs'⟩ := insert_subset_iff.mp hs
      refine le_trans ?_ (ih hs')
      simpa only [insert_erase hx] using share_ge (not_mem_erase x v) hd hp hu hf hg
  rw [← joint_free,← joint_same]
  exact h _ (Subset.refl _)

theorem split_floor (hx : x ∉ v) (D : Finset α) (hp : 0 ≤ p) (hu : p ≤ 1)
    (hf : ∀ s, 0 ≤ f s) (hg : ∀ s, 0 ≤ g s) :
    (1-p)^2 * joint p v D f g ≤ joint p (insert x v) (insert x D) f g := by
  rw [joint_split hx (mem_insert_self ..)]
  simp only [joint_out hx]
  have hq := sub_nonneg.mpr hu
  have hf' (s) : 0 ≤ put x f s := hf _
  have hg' (s) : 0 ≤ put x g s := hg _
  rw [sq,mul_assoc]
  exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (mul_nonneg hp (joint_pos hp hu hf hg'))) hq)
    (mul_nonneg hp (add_nonneg (mul_nonneg hq (joint_pos hp hu hf' hg))
      (mul_nonneg hp (joint_pos hp hu hf' hg'))))

theorem split_bound (hx : x ∉ v) (hd : x ∉ D) (hp : 0 ≤ p) (hu : p < 1)
    (hf : ∀ s, 0 ≤ f s) (hg : ∀ s, 0 ≤ g s) (hf' : Antitone f) (hg' : Antitone g)
    (hF : Supports f F) (hG : Supports g G) :
    joint p (insert x v) D f g ≤ Real.exp (p/(1-p)*loadAt p (F x) (G x)) *
      joint p (insert x v) (insert x D) f g := by
  have hq := sub_pos.mpr hu
  have hc : 0 ≤ loadAt p (F x) (G x) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity
  have h₁ := mul_le_mul_of_nonneg_left (gap_bound (v := v) (D := D) hp hu.le hf hg hf' hg' hF hG x)
    (mul_nonneg hp hq.le)
  rw [← joint_gap hx hd] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (split_floor hx D hp hu.le hf hg)
    (show 0 ≤ p/(1-p)*loadAt p (F x) (G x) by positivity)
  rw [show p/(1-p)*loadAt p (F x) (G x) * ((1-p)^2 * joint p v D f g) =
    p*(1-p)*(loadAt p (F x) (G x) * joint p v D f g) by field_simp; ring] at h₂
  have h₃ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (p/(1-p)*loadAt p (F x) (G x)))
    (joint_pos (v := insert x v) (D := insert x D) hp hu.le hf hg)
  linarith only [h₁,h₂,h₃]

def budget (p : ℝ) (v : Finset α) (F G : α → Finset (Finset α)) :=
  ∑ x ∈ v, p/(1-p)*loadAt p (F x) (G x)

theorem compare (v : Finset α) (hp : 0 ≤ p) (hu : p < 1)
    (hf : ∀ s, 0 ≤ f s) (hg : ∀ s, 0 ≤ g s) (hf' : Antitone f) (hg' : Antitone g)
    (hF : Supports f F) (hG : Supports g G) :
    avg p v f * avg p v g ≤ avg p v (fun s => f s * g s) ∧
    avg p v (fun s => f s * g s) ≤ Real.exp (budget p v F G) * (avg p v f * avg p v g) := by
  refine ⟨harris v hp hu.le hf' hg',?_⟩
  have h (D : Finset α) (hs : D ⊆ v) :
      joint p v ∅ f g ≤ Real.exp (budget p D F G) * joint p v D f g := by
    induction D using Finset.induction_on with
    | empty => simp [budget]
    | @insert x D hd ih =>
      obtain ⟨hx,hs'⟩ := insert_subset_iff.mp hs
      have hb := split_bound (not_mem_erase x v) hd hp hu hf hg hf' hg' hF hG
      rw [insert_erase hx] at hb
      refine (ih hs').trans ((mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans_eq ?_)
      rw [← mul_assoc,← Real.exp_add,budget,budget,sum_insert hd,add_comm]
  rw [← joint_free,← joint_same]
  exact h _ (Subset.refl _)

end
end Conditioning.Decouple
