import RandomGrid.TaggedEntropy

/-! Entropy price of a bad ordered pair in §4. The real-valued D
function is used only when the first law is supported on the second. -/
namespace RandomGrid.Tagged
open Finset Real
noncomputable section

def D (a b : ℝ) := a * log (a/b) - a + b
def penalty (t : ℝ) := t*log t - t + 1
def offCost (η : ℝ) := min (penalty (1-η)) (penalty (1+η))

theorem penalty_pos {t : ℝ} (ht : 0 < t) (hne : t ≠ 1) : 0 < penalty t := by
  have h := log_lt_sub_one_of_pos (inv_pos.mpr ht) (by simpa using hne : t⁻¹ ≠ 1)
  rw [log_inv] at h
  unfold penalty
  linarith [mul_lt_mul_of_pos_left h ht,mul_inv_cancel₀ ht.ne']

theorem offCost_pos {η : ℝ} (he : 0 < η) (hu : η < 1) : 0 < offCost η := by
  exact lt_min (penalty_pos (by linarith) (by linarith)) (penalty_pos (by linarith) (by linarith))

theorem D_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : b = 0 → a = 0) :
    0 ≤ D a b := by
  rcases ha.eq_or_lt with h|h
  · simpa [D,← h] using hb
  have hp := hb.lt_of_ne (fun he => h.ne' (hs he.symm))
  have hl := log_le_sub_one_of_pos (div_pos hp h)
  rw [log_div hp.ne' h.ne'] at hl
  have hu := mul_le_mul_of_nonneg_left hl ha
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ h.ne',mul_one] at hu
  rw [D,log_div h.ne' hp.ne']
  linarith

theorem tangent_D {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (ht : 0 < t) :
    b*penalty t + (a-t*b)*log t ≤ D a b := by
  have hd := D_nonneg ha (mul_pos ht hb).le (fun he => False.elim ((mul_pos ht hb).ne' he))
  rcases ha.eq_or_lt with h|h
  · rw [← h,D,penalty]; simp only [zero_mul]; linarith [mul_pos ht hb]
  rw [D,log_div h.ne' (mul_pos ht hb).ne',log_mul ht.ne' hb.ne'] at hd
  rw [D,log_div h.ne' hb.ne',penalty]
  linarith

theorem off_interval {a b η : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (he : 0 < η) (hu : η < 1) (hout : a/b ∉ Set.Icc (1-η) (1+η)) :
    offCost η * b ≤ D a b := by
  rw [mul_comm]
  by_cases hl : a/b < 1-η
  · have ht : 0 < 1-η := by linarith
    refine le_trans ?_ (tangent_D ha hb ht)
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (min_le_left _ _) hb.le)
      (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ((div_lt_iff₀ hb).mp hl).le)
        (log_nonpos ht.le (by linarith)))
  · have hr : 1+η < a/b := lt_of_not_ge (fun hv => hout ⟨le_of_not_gt hl,hv⟩)
    refine le_trans ?_ (tangent_D ha hb (by linarith : 0 < 1+η))
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (min_le_right _ _) hb.le)
      (mul_nonneg (sub_nonneg.mpr ((lt_div_iff₀ hb).mp hr).le) (log_nonneg (by linarith)))

def KL {ι : Type*} (s : Finset ι) (u v : ι → ℝ) := ∑ i ∈ s, u i * log (u i / v i)

theorem sum_D {ι : Type*} (s : Finset ι) (u v : ι → ℝ)
    (hu : ∑ i ∈ s, u i = 1) (hv : ∑ i ∈ s, v i = 1) :
    (∑ i ∈ s, D (u i) (v i)) = KL s u v := by
  rw [KL]
  simp only [D,sum_add_distrib,sum_sub_distrib,hu,hv,sub_add_cancel]

def bad {ι : Type*} (p : ι → ℝ) (K : ι → ι → ℝ) (η : ℝ) (x y : ι) :=
  0 < p y ∧ K x y / p y ∉ Set.Icc (1-η) (1+η)

theorem bad_pair_bound {ι : Type*} (s : Finset ι) (p : ι → ℝ) (K : ι → ι → ℝ)
    (hp : ∀ x ∈ s, 0 ≤ p x) (hp' : ∑ x ∈ s, p x = 1)
    (hk : ∀ x ∈ s, 0 < p x → ∀ y ∈ s, 0 ≤ K x y)
    (hk' : ∀ x ∈ s, 0 < p x → ∑ y ∈ s, K x y = 1)
    (hs : ∀ x ∈ s, 0 < p x → ∀ y ∈ s, p y = 0 → K x y = 0)
    {η : ℝ} (he : 0 < η) (hu : η < 1) [∀ x, DecidablePred (bad p K η x)] :
    offCost η * (∑ x ∈ s, ∑ y ∈ s with bad p K η x y, p x * p y) ≤
      ∑ x ∈ s, p x * KL s (K x) p := by
  rw [mul_sum]
  apply sum_le_sum
  intro x hx
  rcases (hp x hx).eq_or_lt with hz|hz
  · simp only [← hz,zero_mul,sum_const_zero,mul_zero,le_refl]
  rw [← sum_D s _ _ (hk' x hx hz) hp', ← mul_sum, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hz.le
  rw [mul_sum,sum_filter]
  apply sum_le_sum
  intro y hy
  split
  next hh => exact off_interval (hk x hx hz y hy) hh.1 he hu hh.2
  next => exact D_nonneg (hk x hx hz y hy) (hp y hy) (hs x hx hz y hy)

end
end RandomGrid.Tagged
