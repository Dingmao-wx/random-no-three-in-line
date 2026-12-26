import SizeFourth
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! Two one-sided polynomial bounds transfer deletion statistics to fixed size. -/
namespace Conditioning.Slices
open Finset Decouple
noncomputable section
variable {α : Type*} [DecidableEq α] {v : Finset α} {f : Finset α → ℝ}
  {j m : ℕ} {p : ℝ}


omit [DecidableEq α] in
theorem avg_slice (v : Finset α) (p : ℝ) (f : Finset α → ℝ) :
    avg p v (fun s => slice v s.card f) = avg p v f := by
  unfold avg
  rw [sum_powerset,sum_powerset]
  apply sum_congr rfl
  intro i hi
  have hn : (v.card.choose i:ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hi))).ne'
  let q := p^i * (1-p)^(v.card-i)
  have h (g : Finset α → ℝ) : (∑ s ∈ v.powersetCard i, bernWeight v p s * g s) =
      q * ∑ s ∈ v.powersetCard i, g s := by
    rw [mul_sum]
    apply sum_congr rfl
    intro s hs
    rw [bernWeight,(mem_powersetCard.mp hs).2]
  rw [h,h,sum_powersetCard i v (fun j => slice v j f),nsmul_eq_mul,slice,mul_div_cancel₀ _ hn]

def penalty (m : ℕ) (δ t : ℝ) := (2*m / δ^4) * (3*t^2+t)

theorem fourth_cover {δ m x : ℝ} (hd : 0 < δ) (hm : δ ≤ m) (hx : δ ≤ x) :
    m+x ≤ (2*m / δ^4)*x^4 := by
  have ht : 1 ≤ x/δ := (one_le_div hd).mpr hx
  have he := pow_le_pow_right₀ ht (by decide : 1 ≤ 4)
  rw [pow_one,div_pow] at he
  have ha : m+x ≤ 2*m*(x/δ) := by
    rw [← mul_div_assoc,le_div_iff₀ hd]
    nlinarith [mul_le_mul_of_nonneg_left hx (hd.le.trans hm),
      mul_le_mul_of_nonneg_left hm (hd.le.trans hx)]
  refine (ha.trans (mul_le_mul_of_nonneg_left he (by linarith))).trans_eq ?_
  ring

variable {δ : ℝ}

theorem Deletion.upper (hf : Deletion f) (hm : m ≤ v.card)
    (hp : 0 ≤ p) (hu : p ≤ 1) (hd : 0 < δ) (hs : (v.card:ℝ)*p+δ ≤ m) :
    slice v m f / m * (v.card*p) ≤ avg p v f + penalty m δ (v.card*p) := by
  have hm' : (0:ℝ) < m := by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) v.card) hp]
  have ha := hf.bounds hm
  have h : avg p v (fun s => slice v m f / m * s.card + 0*(1:ℝ)) ≤
      avg p v (fun s => 1*slice v s.card f + (2*m / δ^4)*((s.card:ℝ)-v.card*p)^4) := by
    apply avg_mono hp hu
    intro s hsub
    have hb := hf.bounds (card_le_card hsub)
    rw [zero_mul,add_zero,one_mul]
    by_cases hj : s.card ≤ m
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      rw [div_mul_eq_mul_div,div_le_iff₀ hm',mul_comm,mul_comm _ (m:ℝ)]
      exact hf.compare hj hm
    · refine le_add_of_nonneg_of_le hb.1 ?_
      have hj' : (m:ℝ) ≤ s.card := by exact_mod_cast le_of_not_ge hj
      have ht := fourth_cover hd (show δ ≤ (m:ℝ) by
        linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) v.card) hp])
        (show δ ≤ (s.card:ℝ)-v.card*p by linarith)
      exact (mul_le_of_le_one_left (Nat.cast_nonneg _)
        ((div_le_one hm').mpr ha.2)).trans ((show (s.card:ℝ) ≤ m+(s.card-v.card*p)
          by linarith).trans ht)
  rw [avg_linear,zero_mul,add_zero,size_expectation,avg_linear,one_mul,avg_slice] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (fourth_bound v hp hu) (by positivity)))

theorem Deletion.lower (hf : Deletion f) (hm : 0 < m)
    (hp : 0 ≤ p) (hu : p ≤ 1) (hd : 0 < δ) (hs : (m:ℝ)+δ ≤ v.card*p) :
    avg p v f ≤ slice v m f / m * (v.card*p) + penalty m δ (v.card*p) := by
  have hm' : (0:ℝ) < m := by positivity
  have h : avg p v (fun s => slice v s.card f) ≤
      avg p v (fun s => slice v m f / m * s.card + (2*m / δ^4)*((s.card:ℝ)-v.card*p)^4) := by
    apply avg_mono hp hu
    intro s hsub
    have hb := hf.bounds (card_le_card hsub)
    by_cases hj : m ≤ s.card
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      rw [div_mul_eq_mul_div,le_div_iff₀ hm',mul_comm,mul_comm _ (s.card:ℝ)]
      exact hf.compare hj (card_le_card hsub)
    · have ha := hf.bounds (show m ≤ v.card by
        have hl := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) v.card) hu
        exact_mod_cast (show (m:ℝ) ≤ v.card by linarith))
      refine le_add_of_nonneg_of_le (mul_nonneg (div_nonneg ha.1 hm'.le) (by positivity)) ?_
      have hj' : (s.card:ℝ) ≤ m := by exact_mod_cast le_of_not_ge hj
      have ht : δ ≤ |(s.card:ℝ)-v.card*p| := by linarith [neg_le_abs ((s.card:ℝ)-v.card*p)]
      have he := pow_le_pow_left₀ hd.le ht 4
      rw [Even.pow_abs (by decide : Even 4)] at he
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      exact mul_le_mul (hb.2.trans (by linarith)) he (by positivity) (by positivity)
  rw [avg_slice,avg_linear,size_expectation] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (fourth_bound v hp hu) (by positivity)))

end
end Conditioning.Slices
