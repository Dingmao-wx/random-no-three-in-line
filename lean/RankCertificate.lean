import WitnessMoment

/-! A sufficient deterministic certificate for the blocked insertion term. -/
namespace Conditioning.Stein
open Finset Real Decouple
noncomputable section
variable {α : Type*} [DecidableEq α] [Fintype α] {p : ℝ} {K : ℕ}

variable (G : Links α K) (w : Score α) (m : Finset α → ℕ)

def Certified : Prop :=
  (∀ s x, m (insert x s) = m s ∨ m (insert x s) = m s + 1) ∧
  ∀ s, ∃ T ⊆ s, T.card = m s ∧ ∀ x, x ∉ s → 0 < w.val x (insert x s) →
    m (insert x s) = m s → ∃ y ∈ T, (s ∩ G.nbr y x).Nonempty

def lost (s : Finset α) :=
  ∑ x, w.val x (insert x s) * |(m (insert x s):ℝ) - ↑(m s+1)|

theorem lost_cover (hc : Certified G w m) (s : Finset α) :
    ∃ T ⊆ s, T.card = m s ∧ lost w m s ≤ w.incoming s +
      K * ∑ y ∈ T, (witnessScore G w y).incoming s := by
  obtain ⟨T,hs,hT,h⟩ := hc.2 s
  refine ⟨T,hs,hT,?_⟩
  have he : w.incoming s = ∑ x, if x ∈ s then w.val x s else 0 := by
    rw [← sum_filter,show univ.filter (fun x => x ∈ s) = s by ext; simp,Score.incoming]
  rw [he,mul_sum]
  simp_rw [witness_identity]
  rw [sum_comm (s := T),← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  let a := fun y => ((s ∩ G.nbr y x).card:ℝ) * w.val x (insert x s)
  have ha (y : α) : 0 ≤ a y := mul_nonneg (Nat.cast_nonneg _) (w.pos ..)
  have hb := sum_nonneg (s := T) (fun y _ => ha y)
  by_cases hx : x ∈ s
  · rw [if_pos hx,insert_eq_of_mem hx,Nat.cast_add,Nat.cast_one]
    simp only [sub_add_cancel_left,abs_neg,abs_one,mul_one]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ =>
      mul_nonneg (Nat.cast_nonneg _) (w.pos ..))
  rw [if_neg hx,zero_add]
  rcases hc.1 s x with he'|he'
  · rw [he',Nat.cast_add,Nat.cast_one]
    simp only [sub_add_cancel_left,abs_neg,abs_one,mul_one]
    rcases (w.pos x (insert x s)).eq_or_lt with hh|hh
    · exact hh.symm.le.trans hb
    obtain ⟨y,hy,hpos⟩ := h x hx hh he'
    have hl : (1:ℝ) ≤ (s ∩ G.nbr y x).card := by exact_mod_cast card_pos.mpr hpos
    exact (le_mul_of_one_le_left hh.le hl).trans (single_le_sum (f := a)
      (fun y _ => ha y) hy)
  · rw [he',sub_self,abs_zero,mul_zero]
    exact hb

omit [Fintype α] in
theorem cut_load (s T : Finset α) (hs : T ⊆ s) {b : ℝ} (hb : 0 < b) :
    (∑ y ∈ T, (witnessScore G w y).incoming s) ≤ T.card * b + loadSum G w s / b := by
  let f := fun y => (witnessScore G w y).incoming s
  have he : (∑ y ∈ T, f y ^ 2) ≤ loadSum G w s :=
    sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)
  refine le_trans ?_ (add_le_add le_rfl (div_le_div_of_nonneg_right he hb.le))
  rw [← nsmul_eq_mul,← sum_const,div_eq_mul_inv,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  change f y ≤ b + f y ^ 2 * b⁻¹
  rw [← div_eq_mul_inv,← sub_le_iff_le_add',le_div_iff₀ hb]
  nlinarith [sq_nonneg (f y - b)]

end
end Conditioning.Stein
