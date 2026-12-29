import SliceLimit
import SliceAverage
import Mathlib.Analysis.MeanInequalitiesPow

/-! Moment comparison for any statistic satisfying the deletion inequality. -/
namespace SliceLaw
open Finset Conditioning Conditioning.Slices
noncomputable section
variable {α : Type*} [DecidableEq α] {V : Finset α}
  {f : Finset α → ℝ} {m j : ℕ} {p : ℝ}

omit [DecidableEq α] in
theorem avg_slice_eq (S : Finset α) (j : ℕ) (f : Finset α → ℝ) :
    avg S j f = slice S j f := by rw [avg,slice,div_eq_inv_mul]

omit [DecidableEq α] in
theorem uniform_jensen (V : Finset α) (hj : j ≤ V.card)
    (hf : ∀ S, 0 ≤ f S) (q : ℕ) :
    (avg V j f)^q ≤ avg V j (fun S => (f S)^q) := by
  let w := (V.card.choose j : ℝ)⁻¹
  have mass : (∑ _S ∈ V.powersetCard j, w) = 1 := by
    rw [sum_const,nsmul_eq_mul,card_powersetCard]
    exact mul_inv_cancel₀ (pos_choose hj).ne'
  unfold avg
  rw [mul_sum,mul_sum]
  exact Real.pow_arith_mean_le_arith_mean_pow _ (fun _ => w) f
    (fun _ _ => (inv_pos.mpr (pos_choose hj)).le) mass (fun S _ => hf S) q

theorem thin_power (hf : Deletion f) (hp : 0 < m) (hm : m ≤ V.card) (hj : j ≤ m)
    (q : ℕ) :
    ((j:ℝ)/m)^q * avg V m (fun S => (f S)^q) ≤ avg V j (fun S => (f S)^q) := by
  rw [← avg_mul, ← avg_inside V hm hj]
  apply avg_le
  intro S hs
  have c := (mem_powersetCard.mp hs).2
  have full : avg S m f = f S := by
    rw [← c, avg]
    simp
  have le := hf.compare hj c.ge
  rw [← avg_slice_eq, full, ← avg_slice_eq] at le
  rw [← mul_pow]
  refine (pow_le_pow_left₀ (mul_nonneg (by positivity) (hf.nn S)) ?_ q).trans
    (uniform_jensen S (hj.trans c.ge) hf.nn q)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm _ (m:ℝ)]
  exact le

def truncatedSize (m : ℕ) (S : Finset α) : ℝ :=
  if S.card ≤ m then S.card else 0

theorem truncated_deletion (m : ℕ) : Deletion (truncatedSize (α := α) m) := by
  refine ⟨fun S => ?_,fun S => ?_,fun S => ?_⟩
  · unfold truncatedSize; split <;> positivity
  · unfold truncatedSize; split <;> simp
  · by_cases h : S.card ≤ m
    · rw [truncatedSize,if_pos h]
      by_cases h0 : S.card = 0
      · simp [card_eq_zero.mp h0]
      have e (x : α) (hx : x ∈ S) : truncatedSize m (S.erase x) = (S.card:ℝ)-1 := by
        rw [truncatedSize,card_erase_of_mem hx,if_pos (by omega),Nat.cast_sub (by omega)]
        simp
      rw [sum_congr rfl e,sum_const,nsmul_eq_mul,mul_comm]
    · rw [truncatedSize,if_neg h,mul_zero]
      apply sum_nonneg
      intro x _
      unfold truncatedSize
      split <;> positivity

theorem truncated_lower (hm : m ≤ V.card) (hp : 0 ≤ p) (hu : p ≤ 1)
    {δ : ℝ} (hd : 0 < δ) (hs : (V.card:ℝ)*p+δ ≤ m) :
    (V.card:ℝ)*p - penalty m δ (V.card*p) ≤ Decouple.avg p V (truncatedSize m) := by
  have pm : 0 < (m:ℝ) := by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) V.card) hp]
  have eq : slice V m (truncatedSize m) = (m:ℝ) := by
    refine Eq.trans ?_ (slice_const V hm (m:ℝ))
    rw [← avg_slice_eq,← avg_slice_eq]
    exact avg_eq fun S hS => by simp [truncatedSize,(mem_powersetCard.mp hS).2]
  have h := (truncated_deletion m).upper hm hp hu hd hs
  rw [eq,div_self pm.ne',one_mul] at h
  exact sub_le_iff_le_add.mpr h

/-- The coefficient is the retained first moment divided by the target size. -/
theorem mixture_power (hf : Deletion f) (hm : m ≤ V.card) (pm : 0 < m)
    (hp : 0 ≤ p) (hu : p ≤ 1) (q : ℕ) (hq : 0 < q) :
    (Decouple.avg p V (truncatedSize m) / m)^q *
      avg V m (fun S => (f S)^q) ≤ Decouple.avg p V (fun S => (f S)^q) := by
  let g := fun S : Finset α => truncatedSize m S / m
  let e := fun S : Finset α => (f S)^q
  have he (S : Finset α) : 0 ≤ e S := pow_nonneg (hf.nn S) _
  have hnn (i : ℕ) : 0 ≤ avg V i e := by
    exact mul_nonneg (by positivity : 0 ≤ (V.card.choose i : ℝ)⁻¹)
      (sum_nonneg fun S _ => he S)
  have weights (S : Finset α) (_ : S ∈ V.powerset) : 0 ≤ bernWeight V p S := by
    have h := sub_nonneg.mpr hu
    unfold bernWeight
    positivity
  have mass : ∑ S ∈ V.powerset, bernWeight V p S = 1 := by
    simpa only [Decouple.avg,mul_one] using Decouple.avg_const p 1 V
  have hpos (S : Finset α) (_ : S ∈ V.powerset) : 0 ≤ g S :=
    div_nonneg ((truncated_deletion m).nn _) (by positivity)
  have jensen : (Decouple.avg p V g)^q ≤ Decouple.avg p V (fun S => (g S)^q) :=
    Real.pow_arith_mean_le_arith_mean_pow _ _ _ weights mass hpos q
  have linear : Decouple.avg p V g = Decouple.avg p V (truncatedSize m) / m := by
    simp only [Decouple.avg,g,div_eq_mul_inv,← mul_assoc,← sum_mul]
  rw [← linear]
  refine (mul_le_mul_of_nonneg_right jensen (hnn m)).trans ?_
  change Decouple.avg p V (fun S => (g S)^q) * avg V m e ≤ Decouple.avg p V e
  rw [← avg_slice V p e]
  have bd : Decouple.avg p V (fun S => (g S)^q * avg V m e) ≤
      Decouple.avg p V (fun S => slice V S.card e) := by
    apply Decouple.avg_mono hp hu
    intro S _
    rw [← avg_slice_eq]
    by_cases c : S.card ≤ m
    · simp only [g,truncatedSize,if_pos c]
      exact thin_power hf pm hm c q
    · simp only [g,truncatedSize,if_neg c,zero_div,zero_pow hq.ne',zero_mul]
      exact hnn _
  refine le_trans (le_of_eq ?_) bd
  simp only [Decouple.avg,sum_mul,mul_assoc]

end
end SliceLaw
