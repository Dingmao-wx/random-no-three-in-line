import SliceCoarse
import Mathlib.Analysis.Normed.Module.Basic

/-! A chord test for a strict discrete maximum, including nonsmooth norms. -/
namespace SliceLaw
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

theorem norm_bend (a b c : E) {B : ℝ} (h : ‖c-b-(b-a)‖ ≤ B) :
    ‖b‖ - ‖a‖ ≤ ‖c‖ - ‖b‖ + B := by
  have h' : ‖b + b‖ ≤ ‖a‖ + ‖c‖ + B := by
    calc
      _ = ‖a+c-(c-b-(b-a))‖ := by congr 1; abel
      _ ≤ ‖a+c‖ + ‖c-b-(b-a)‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add (norm_add_le _ _) h
  rw [← two_smul ℝ b, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h'
  linarith

theorem chord_sum (f : ℕ → ℝ) (k z : ℕ) (B : ℝ)
    (hb : ∀ i < z, f (k+i+1) - f (k+i) ≤ f (k+i+2) - f (k+i+1) + B) :
    f (k+1) - f k ≤ f (k+z+1) - f (k+z) + z*B ∧
    z*(f (k+1) - f k) ≤ f (k+z) - f k + (z:ℝ)*(z-1)*B/2 := by
  induction z with
  | zero => simp
  | succ z ih =>
    obtain ⟨h1,h2⟩ := ih (fun i hi => hb i (by omega))
    have h3 := hb z (by omega)
    rw [← Nat.add_assoc]
    push_cast
    constructor <;> linarith

theorem norm_chord (A : ℕ → E) (k z : ℕ) (B : ℝ)
    (hb : ∀ i < z, ‖A (k+i+2)-A (k+i+1)-(A (k+i+1)-A (k+i))‖ ≤ B) :
    z*(‖A (k+1)‖ - ‖A k‖) ≤ ‖A (k+z)‖ - ‖A k‖ + (z:ℝ)*(z-1)*B/2 :=
  (chord_sum (fun i => ‖A i‖) k z B (fun i hi => norm_bend _ _ _ (hb i hi))).2

theorem strict_step (A : ℕ → E) (G : ℕ → ℝ) (k z : ℕ) (B e : ℝ)
    (hb : ∀ i < z, ‖A (k+i+2)-A (k+i+1)-(A (k+i+1)-A (k+i))‖ ≤ B)
    (h0 : |‖A k‖ - G k| ≤ e) (hz : |‖A (k+z)‖ - G (k+z)| ≤ e)
    (hg : 2*e + (z:ℝ)*(z-1)*B/2 < G k - G (k+z)) : ‖A (k+1)‖ < ‖A k‖ := by
  by_contra! hn
  have hh := mul_nonneg (Nat.cast_nonneg (α := ℝ) z) (sub_nonneg.mpr hn)
  linarith [(abs_le.mp h0).1, (abs_le.mp hz).2, norm_chord A k z B hb]


theorem unique_peak (A : ℕ → E) (G : ℕ → ℝ) (m r N z : ℕ) (B e : ℝ)
    (hb : ∀ k, m ≤ k → k < r → ∀ i < z,
      ‖A (k+i+2)-A (k+i+1)-(A (k+i+1)-A (k+i))‖ ≤ B)
    (he : ∀ k, m ≤ k → k < r+z → |‖A k‖ - G k| ≤ e)
    (hg : ∀ k, m ≤ k → k < r → 2*e + (z:ℝ)*(z-1)*B/2 < G k - G (k+z))
    (ht : ∀ k, m < k → r < k → k ≤ N → ‖A k‖ < ‖A m‖) :
    ∀ k, m < k → k ≤ N → ‖A k‖ < ‖A m‖ := by
  intro k hmk hk
  by_cases hr : r < k
  · exact ht k hmk hr hk
  clear hk
  induction k with
  | zero => omega
  | succ k ih =>
    have h := strict_step A G k z B e (hb k (by omega) (by omega))
      (he k (by omega) (by omega)) (he (k+z) (by omega) (by omega))
      (hg k (by omega) (by omega))
    by_cases hm : m = k
    · rwa [hm]
    exact h.trans (ih (by omega) (by omega))

open Finset in
/-- Two parts of opposite sign meet at a single output.
    P and Q are the transported positive and negative measures. -/
theorem overlap_loss {ι : Type*} (S : Finset ι) (j : ι) (hj : j ∈ S)
    (P Q : ι → ℝ) (hp : ∀ i ∈ S, 0 ≤ P i) (hq : ∀ i ∈ S, 0 ≤ Q i)
    {a b : ℝ} (ha : a ≤ P j) (hb : b ≤ Q j) :
    (∑ i ∈ S, |P i - Q i|) + 2 * min a b ≤ ∑ i ∈ S, (P i + Q i) := by
  classical
  have aux : (∑ i ∈ S, |P i - Q i|) + 2 * min a b =
      ∑ i ∈ S, (|P i - Q i| + if i = j then 2 * min a b else 0) := by
    rw [sum_add_distrib]
    simp [hj]
  rw [aux]
  refine sum_le_sum ?_
  intro i hi
  split
  · next h =>
      subst i
      rw [abs_eq_max_neg]
      have h1 := min_le_left a b
      have h2 := min_le_right a b
      rcases max_choice (P j - Q j) (-(P j - Q j)) with h|h <;> rw [h] <;> linarith
  · rw [add_zero, abs_le]
    constructor <;> linarith [hp i hi, hq i hi]

end SliceLaw
