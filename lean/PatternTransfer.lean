import PathVariation
import PatternLimit

/-! Transfer bounded tests of the full isolate pattern between sampling models. -/
namespace Conditioning.Arrival
open Finset Slices
noncomputable section
open scoped Classical
variable {α : Type*} [Fintype α] [DecidableEq α] {i j m : ℕ}

open Decouple Pattern
variable (H : Finset (Finset α)) {a b : ℕ} {g : Finset α → ℝ}

def fixedWeight (α : Type*) [Fintype α] (m : ℕ) (s : Finset α) :=
  if s.card = m then (1:ℝ) / (Fintype.card α).choose m else 0

omit [DecidableEq α] in
theorem fixed_eval (m : ℕ) (f : Finset α → ℝ) :
    evaluate (fixedWeight α m) id f = slice univ m f := by
  rw [uniform_moment,evaluate]
  simp only [id_eq,fixedWeight,ite_mul,zero_mul,card_univ]
  rw [← sum_filter,powersetCard_eq_filter]

theorem fixed_pattern (m : ℕ) (g : Finset α → ℝ) :
    evaluate (fixedWeight α m) (iso H) g = slice univ m (fun s => g (iso H s)) :=
  fixed_eval m (fun s => g (iso H s))

theorem slice_variation (hg : ∀ S, |g S| ≤ 1) (ha : 0 < a)
    (hai : a ≤ i) (hib : i ≤ b) (haj : a ≤ j) (hjb : j ≤ b) (hb : b ≤ Fintype.card α) :
    |slice univ i (fun s => g (iso H s)) - slice univ j (fun s => g (iso H s))| ≤
      2 * budget H a b := by
  rw [← prefix_average (hib.trans hb),← prefix_average (hjb.trans hb)]
  have he (σ : Ranking α) : |g (traceSet H σ i) - g (traceSet H σ j)| ≤
      2 * ∑ k ∈ Ico a b, cost H σ k := by
    rcases le_total i j with h|h
    · exact trace_interval H hg σ hai h hjb
    · rw [abs_sub_comm]; exact trace_interval H hg σ haj h hib
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cost_budget H ha (hai.trans hib) hb)
    (by norm_num))
  unfold expect
  rw [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card (Ranking α))),← sum_sub_distrib,
    ← mul_div_assoc,mul_sum]
  exact div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun σ _ => he σ))
    (Nat.cast_nonneg _)

omit [DecidableEq α] in
theorem slice_bounded {f : Finset α → ℝ} (hf : ∀ S, |f S| ≤ 1) (hi : i ≤ Fintype.card α) :
    |slice univ i f| ≤ 1 := by
  rw [slice,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) ((univ : Finset α).card.choose i)),card_univ,
    div_le_iff₀ (by exact_mod_cast Nat.choose_pos hi),one_mul]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1 (fun S _ => hf S)).trans_eq ?_)
  rw [nsmul_eq_mul,mul_one,card_powersetCard,card_univ]

theorem transfer_bound (hg : ∀ S, |g S| ≤ 1) {p δ : ℝ}
    (hp : 0 ≤ p) (hu : p ≤ 1) (hd : 0 < δ) (ha : 0 < a)
    (ham : a ≤ m) (hmb : m ≤ b) (hb : b ≤ Fintype.card α)
    (hl : (a:ℝ)+δ ≤ Fintype.card α*p) (hr : Fintype.card α*p+δ ≤ b) :
    |evaluate (fixedWeight α m) (iso H) g - evaluate (bernWeight univ p) (iso H) g| ≤
      2*budget H a b + 2/δ^2*(Fintype.card α*p) := by
  let f := fun s => g (iso H s)
  let V := (univ : Finset α)
  have he := slice_variation H hg ha ham hmb ham hmb hb
  rw [sub_self,abs_zero] at he
  have h : avg p V (fun s => |slice V m f - slice V s.card f|) ≤
      avg p V (fun s => 1*(2*budget H a b)+2/δ^2*((s.card:ℝ)-V.card*p)^2) := by
    apply avg_mono hp hu
    intro s hs
    rw [one_mul,show V.card = Fintype.card α from card_univ]
    by_cases hi : a ≤ s.card ∧ s.card ≤ b
    · exact le_add_of_le_of_nonneg (slice_variation H hg ha ham hmb hi.1 hi.2 hb) (by positivity)
    · have ht : δ ≤ |(s.card:ℝ)-Fintype.card α*p| := by
        rcases lt_or_ge s.card a with h'|h'
        · have : (s.card:ℝ) < a := by exact_mod_cast h'
          linarith [neg_le_abs ((s.card:ℝ)-Fintype.card α*p)]
        · have : (b:ℝ) < s.card := by exact_mod_cast lt_of_not_ge (fun h'' => hi ⟨h',h''⟩)
          linarith [le_abs_self ((s.card:ℝ)-Fintype.card α*p)]
      have hz := pow_le_pow_left₀ hd.le ht 2
      rw [sq_abs] at hz
      have hf (S : Finset α) : |f S| ≤ 1 := hg _
      have hx : s.card ≤ Fintype.card α := (card_le_card hs).trans_eq card_univ
      refine le_add_of_nonneg_of_le he ((abs_sub _ _).trans
        ((add_le_add (slice_bounded hf (hmb.trans hb)) (slice_bounded hf hx)).trans ?_))
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      linarith
  have hv : central V p 2 ≤ Fintype.card α*p := by
    rw [(central_exact V p).2.1,show V.card = Fintype.card α from card_univ]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hp (by linarith)) (by positivity)
  rw [avg_linear,avg_const,one_mul] at h
  refine le_trans ?_ (h.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hv (by positivity))))
  rw [fixed_pattern]
  change |slice V m f - avg p V f| ≤ _
  rw [← avg_slice]
  conv_lhs => arg 1; lhs; rw [← avg_const p (slice V m f) V]
  rw [avg,avg,avg,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)
  have hq := sub_nonneg.mpr hu
  rw [← mul_sub,abs_mul,abs_of_nonneg (show 0 ≤ bernWeight V p s by unfold bernWeight; positivity)]

end
end Conditioning.Arrival
