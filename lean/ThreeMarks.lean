import CentralSlices

/-! Uniform transfer for any nonnegative sum of decreasing terms with at most three marks. -/
namespace Conditioning.Bridges
open Finset Real Decouple Stein Slices
noncomputable section
variable {α : Type*} [DecidableEq α] [Fintype α] {p : ℝ}

variable {v D : Finset α} {f : Finset α → ℝ} {j m : ℕ}

def Three (f : Finset α → ℝ) : Prop :=
  (∀ s, 0 ≤ f s) ∧ ∀ s, ((s.card:ℝ)-3)*f s ≤ ∑ x ∈ s, f (s.erase x)

omit [Fintype α] in
theorem three_mark (hd : D.card ≤ 3) (hf : ∀ s, 0 ≤ f s) (ha : Antitone f) :
    Three (mark D f) := by
  have hn (s) : 0 ≤ mark D f s := by unfold mark; split <;> simp [hf]
  refine ⟨hn,fun s => ?_⟩
  by_cases hs : D ⊆ s
  · have he : ((s.card:ℝ)-3)*mark D f s ≤ ∑ _ ∈ s \ D, f s := by
      rw [mark,if_pos hs,sum_const,nsmul_eq_mul,card_sdiff hs,Nat.cast_sub (card_le_card hs)]
      exact mul_le_mul_of_nonneg_right (sub_le_sub_left (show (D.card:ℝ) ≤ 3 by exact_mod_cast hd) (s.card:ℝ)) (hf _)
    refine he.trans (le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg
      (show s \ D ⊆ s from sdiff_subset) (fun x _ _ => hn (s.erase x))))
    intro x hx
    rw [mark,if_pos (subset_erase.mpr ⟨hs,(mem_sdiff.mp hx).2⟩)]
    exact ha (erase_subset ..)
  rw [mark,if_neg hs,mul_zero]
  exact sum_nonneg fun x _ => hn _

omit [Fintype α] in
theorem three_sum {β : Type*} (b : Finset β) (g : β → Finset α → ℝ)
    (hg : ∀ i ∈ b, Three (g i)) : Three (fun s => ∑ i ∈ b, g i s) := by
  refine ⟨fun s => sum_nonneg (fun i hi => (hg i hi).1 s),fun s => ?_⟩
  rw [mul_sum,sum_comm (s := s)]
  exact sum_le_sum fun i hi => (hg i hi).2 s

omit [Fintype α] in
theorem three_step (hf : Three f) (hj : j < v.card) :
    ((j:ℝ)-2) * slice v (j+1) f ≤ ((j:ℝ)+1) * slice v j f := by
  have h : ((j:ℝ)-2) * (∑ s ∈ v.powersetCard (j+1), f s) ≤
      ((v.card-j:ℕ):ℝ) * ∑ s ∈ v.powersetCard j, f s := by
    rw [mul_sum,mul_sum]
    refine le_trans ?_ ((Factorial.peel v j (fun U _ => f U)).trans ?_).le
    · apply sum_le_sum
      intro s hs
      have hh := hf.2 s
      rw [(mem_powersetCard.mp hs).2,Nat.cast_add,Nat.cast_one,
        show (j:ℝ)+1-3 = j-2 by ring] at hh
      exact hh
    · apply sum_congr rfl
      intro s hs
      obtain ⟨ha,hb⟩ := mem_powersetCard.mp hs
      rw [sum_const,nsmul_eq_mul,card_sdiff ha,hb]
  have h₁ : (0:ℝ) < v.card.choose (j+1) := by exact_mod_cast Nat.choose_pos hj
  have h₂ : (0:ℝ) < v.card.choose j := by exact_mod_cast Nat.choose_pos hj.le
  have he : (v.card.choose (j+1):ℝ)*((j:ℝ)+1) =
      (v.card.choose j:ℝ)*(↑(v.card-j:ℕ):ℝ) := by exact_mod_cast Nat.choose_succ_right_eq _ _
  rw [slice,slice,← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ h₁ h₂]
  rw [mul_comm _ (v.card.choose (j+1):ℝ),← mul_assoc,he,
    mul_assoc (v.card.choose j:ℝ),mul_comm _ (v.card.choose j:ℝ)]
  exact mul_le_mul_of_nonneg_left h h₂.le

def triple (x : ℝ) := x*(x-1)*(x-2)

omit [Fintype α] in
theorem three_compare (hf : Three f) (hj : 2 < (j:ℝ)) (h : j ≤ m) (hm : m ≤ v.card) :
    triple j * slice v m f ≤ triple m * slice v j f := by
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ i hi ih =>
    have ht : 2 < (i:ℝ) := hj.trans_le (by exact_mod_cast hi)
    have h₁ := mul_le_mul_of_nonneg_left (three_step hf hm)
      (show 0 ≤ triple j by unfold triple; exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith))
    have h₂ := mul_le_mul_of_nonneg_left (ih (by omega)) (show 0 ≤ (i:ℝ)+1 by positivity)
    apply le_of_mul_le_mul_left _ (show 0 < (i:ℝ)-2 by linarith)
    rw [Nat.cast_add,Nat.cast_one]
    unfold triple at *
    linarith only [h₁,h₂]

theorem three_slice (h : Central α p m) (hf : Three f) :
    slice univ m f ≤ 27648 * avg p univ f := by
  have hv : m ≤ (univ : Finset α).card := by rw [card_univ]; exact h.valid
  have he : slice univ m f / 27 ≤ 1024 * avg p univ f := by
    apply low_band h hf.1 (div_nonneg (slice_nn hf.1 m) (by norm_num))
    intro j hj hm
    have hj' : 2 < (j:ℝ) := by linarith [h.large]
    have ht : 2 < (m:ℝ) := by linarith [h.large,h.lo]
    have hh := three_compare hf hj' hm hv
    have h₁ : triple m ≤ 27*triple j := by
      unfold triple
      rw [show 27*((j:ℝ)*(j-1)*(j-2)) = (3*j)*(3*(j-1))*(3*(j-2)) by ring]
      gcongr <;> nlinarith [h.large,h.hi]
    apply le_of_mul_le_mul_left _ (show 0 < triple m by
      unfold triple; exact mul_pos (mul_pos (by positivity) (by linarith)) (by linarith))
    linarith only [hh,mul_le_mul_of_nonneg_right h₁ (slice_nn hf.1 m)]
  linarith

end
end Conditioning.Bridges
