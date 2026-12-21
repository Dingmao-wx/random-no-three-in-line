import RandomGrid.Information

/-! Telescoping the expected information along an exchangeable reveal.
Histories can use any finite encoding. No independence is imposed. -/
namespace RandomGrid.Tagged
open Finset Real
noncomputable section

theorem info_range {ι : Type*} {s : Finset ι} {p : ι → ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (ht : ∑ i ∈ s, p i = 1) :
    -log (s.card:ℝ) ≤ info s p (fun _ => 1) (fun _ => 1) ∧
    info s p (fun _ => 1) (fun _ => 1) ≤ 0 := by
  have hs : (0:ℝ) < s.card := by
    have hne : s.Nonempty := by
      by_contra hh
      rw [not_nonempty_iff_eq_empty.mp hh,sum_empty] at ht
      exact zero_ne_one ht
    exact_mod_cast card_pos.mpr hne
  simp only [info,one_mul,term,div_one]
  constructor
  · have haux : ∀ i ∈ s, -(p i * log (s.card:ℝ)) + p i - (s.card:ℝ)⁻¹ ≤ p i * log (p i) := by
      intro i hi
      have hh := D_nonneg (hp i hi) (inv_pos.mpr hs).le
        (fun h => False.elim ((inv_pos.mpr hs).ne' h))
      rcases (hp i hi).eq_or_lt with he|he
      · simp [← he,hs.le]
      rw [D,log_div he.ne' (inv_pos.mpr hs).ne',log_inv] at hh
      linarith
    have hh := sum_le_sum haux
    rw [sum_sub_distrib,sum_add_distrib,sum_neg_distrib,← sum_mul,ht,sum_const,
      nsmul_eq_mul,mul_inv_cancel₀ hs.ne'] at hh
    linarith
  · apply sum_nonpos
    intro i hi
    exact mul_nonpos_of_nonneg_of_nonpos (hp i hi)
      (log_nonpos (hp i hi) ((single_le_sum hp hi).trans_eq ht))

structure Reveal (ι Ω : Type*) (s : Finset ι) (m : ℕ) where
  histories : ℕ → Finset Ω
  w : ℕ → Ω → ℝ
  p : ℕ → Ω → ι → ℝ
  K : ℕ → Ω → ι → ι → ℝ
  nn : ∀ i ≤ m, ∀ a ∈ histories i, 0 ≤ w i a
  total : ∀ i ≤ m, ∑ a ∈ histories i, w i a = 1
  pn : ∀ i ≤ m, ∀ a ∈ histories i, ∀ j ∈ s, 0 ≤ p i a j
  pt : ∀ i ≤ m, ∀ a ∈ histories i, ∑ j ∈ s, p i a j = 1
  step : ∀ i < m, ∀ a ∈ histories i, Step s (p i a) (K i a)
  transport : ∀ i < m, ∀ F : (ι → ℝ) → ℝ,
    (∑ a ∈ histories (i+1), w (i+1) a * F (p (i+1) a)) =
      ∑ a ∈ histories i, w i a * ∑ j ∈ s, p i a j * F (K i a j)

namespace Reveal
variable {ι Ω : Type*} {s : Finset ι} {m : ℕ} (R : Reveal ι Ω s m)

def G (c u : ι → ℝ) (i : ℕ) :=
  ∑ a ∈ R.histories i, R.w i a * info s (R.p i a) c u

def loss (c : ι → ℝ) (i : ℕ) :=
  ∑ a ∈ R.histories i, R.w i a * increment s (R.p i a) c (R.K i a)

theorem increment_identity (c u : ι → ℝ)
    (hu : ∀ i < m, ∀ a ∈ R.histories i, ∀ j ∈ s, u j = 0 → R.p i a j = 0)
    (i : ℕ) (hi : i < m) :
    R.G c u (i+1) - R.G c u i = R.loss c i := by
  unfold G loss
  rw [R.transport i hi (fun p => info s p c u),← sum_sub_distrib]
  apply sum_congr rfl
  intro a ha
  rw [← mul_sub, (R.step i hi a ha).increment_eq c u (hu i hi a ha)]

theorem mono_step (c u : ι → ℝ) (hc : ∀ j ∈ s, 0 ≤ c j)
    (hu : ∀ i < m, ∀ a ∈ R.histories i, ∀ j ∈ s, u j = 0 → R.p i a j = 0)
    (i : ℕ) (hi : i < m) : R.G c u i ≤ R.G c u (i+1) := by
  rw [← sub_nonneg,R.increment_identity c u hu i hi]
  exact sum_nonneg fun a ha => mul_nonneg (R.nn i hi.le a ha)
    ((R.step i hi a ha).increment_nonneg c hc)

theorem unweighted_bound (i : ℕ) (hi : i ≤ m) :
    -log (s.card:ℝ) ≤ R.G (fun _ => 1) (fun _ => 1) i ∧
    R.G (fun _ => 1) (fun _ => 1) i ≤ 0 := by
  have hh := fun a ha => info_range (R.pn i hi a ha) (R.pt i hi a ha)
  constructor
  · have hl := sum_le_sum (s := R.histories i) (fun a ha =>
      mul_le_mul_of_nonneg_left (hh a ha).1 (R.nn i hi a ha))
    rw [← sum_mul,R.total i hi,one_mul] at hl
    exact hl
  · exact sum_nonpos fun a ha => mul_nonpos_of_nonneg_of_nonpos (R.nn i hi a ha) (hh a ha).2

theorem total_loss : ∑ i ∈ range m, R.loss (fun _ => 1) i ≤ log (s.card:ℝ) := by
  have hu : ∀ i < m, ∀ a ∈ R.histories i, ∀ j ∈ s, (1:ℝ) = 0 → R.p i a j = 0 :=
    fun _ _ _ _ _ _ hh => False.elim (one_ne_zero hh)
  have he := sum_congr (s₁ := range m) rfl (fun i hi =>
    R.increment_identity (fun _ => 1) (fun _ => 1) hu i (mem_range.mp hi))
  rw [sum_range_sub] at he
  rw [← he]
  linarith [(R.unweighted_bound 0 (Nat.zero_le _)).1,(R.unweighted_bound m le_rfl).2]

def badWeight (η : ℝ) (i : ℕ) : ℝ := by
  classical
  exact ∑ a ∈ R.histories i, R.w i a * ∑ x ∈ s,
    ∑ y ∈ s with bad (R.p i a) (R.K i a) η x y, R.p i a x * R.p i a y

theorem total_bad {η : ℝ} (he : 0 < η) (hu : η < 1) :
    ∑ i ∈ range m, R.badWeight η i ≤ log (s.card:ℝ) / offCost η := by
  classical
  rw [le_div_iff₀ (offCost_pos he hu),mul_comm,mul_sum]
  refine le_trans ?_ R.total_loss
  apply sum_le_sum
  intro i hi
  rw [badWeight,mul_sum,loss]
  apply sum_le_sum
  intro a ha
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((R.step i (mem_range.mp hi) a ha).bad_cost he hu)
    (R.nn i (mem_range.mp hi).le a ha)

end Reveal
end
end RandomGrid.Tagged
