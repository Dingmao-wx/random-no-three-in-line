import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Local finite inequalities in the proof of the joint count.
   No probabilistic or asymptotic statements are assumed or proved here. -/
namespace JointCharge
open Real Finset
noncomputable section

/-- M is the set of matching coordinates of one ordered triple.
    At j in H all three positions are heavy. No factor j occurs there. -/
theorem first_match (M H : Finset ℕ) :
    M.card ≤ (if M.Nonempty then 1 else 0) +
      ∑ j ∈ M, (if j ∈ H then 1 else (M.filter (· < j)).card) := by
  classical
  by_cases h : M.Nonempty
  · rw [if_pos h]
    let i := M.min' h
    have hi : i ∈ M := M.min'_mem h
    let f := fun j => if j ∈ H then 1 else (M.filter (· < j)).card
    have key : ∑ _j ∈ M.erase i, (1 : ℕ) ≤ ∑ j ∈ M.erase i, f j := by
      refine sum_le_sum ?_
      intro j hj
      obtain ⟨hne, hm⟩ := mem_erase.mp hj
      have hl : i < j := lt_of_le_of_ne (M.min'_le j hm) (Ne.symm hne)
      unfold f
      split
      · exact le_rfl
      · exact card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, hl⟩⟩
    simp only [sum_const, smul_eq_mul, mul_one] at key
    have a := card_erase_add_one hi
    have b := add_sum_erase M f hi
    change M.card ≤ 1 + ∑ j ∈ M, f j
    omega
  · simp [not_nonempty_iff_eq_empty.mp h]

variable {ι : Type*}

/-- For a fixed earlier colour, a is the reduced joint mass in each
    current colour. l is the light part. -/
theorem light_row (s : Finset ι) (a l : ι → ℝ) (C u : ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, l i ≤ C) (hC : 0 ≤ C)
    (hu : ∑ i ∈ s, a i ≤ u) :
    ∑ i ∈ s, l i * (a i)^2 ≤ C * u^2 := by
  have un : 0 ≤ u := (sum_nonneg ha).trans hu
  calc
    _ ≤ ∑ i ∈ s, C * (u * a i) := by
      refine sum_le_sum ?_
      intro i hi
      have ai := ha i hi
      have au := (single_le_sum ha hi).trans hu
      exact (mul_le_mul_of_nonneg_right (hl i hi) (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (by rw [sq]; exact mul_le_mul_of_nonneg_right au ai) hC)
    _ = C * (u * ∑ i ∈ s, a i) := by rw [← mul_sum, ← mul_sum]
    _ ≤ _ := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu un) hC

/-- Unnormalised exponential tilt, valid also at atoms of mass zero. -/
theorem tilt_atom (x q t : ℝ) (hx : 0 ≤ x) (hq : 0 < q) :
    t * x - q * (exp t - 1) ≤ x * log (x/q) - x + q := by
  rcases hx.eq_or_lt with he | hp
  · rw [← he]
    linarith [mul_pos hq (exp_pos t)]
  have h := log_le_sub_one_of_pos (div_pos (mul_pos hq (exp_pos t)) hp)
  rw [log_div (mul_pos hq (exp_pos t)).ne' hp.ne', log_mul hq.ne' (exp_pos t).ne',
      log_exp] at h
  have h' := mul_le_mul_of_nonneg_right h hp.le
  conv_rhs at h' => rw [sub_mul, div_mul_cancel₀ _ hp.ne']
  rw [log_div hp.ne' hq.ne']
  linarith

/-- Divergence from the uniform law pays for the total probability on A.
    At t=(1-2γ) log b the error on a list of size O(b^γ) is O(b^{-γ}). -/
theorem list_bound (s A : Finset ι) (x : ι → ℝ) (q t : ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hq : 0 < q)
    (hA : A ⊆ s) (hp : ∑ i ∈ s, x i = 1) (hu : (s.card : ℝ)*q = 1) :
    t * (∑ i ∈ A, x i) - A.card * (q * (exp t - 1)) ≤
        ∑ i ∈ s, x i * log (x i/q) := by
  classical
  have h := sum_le_sum (s:=s) fun i hi =>
    tilt_atom (x i) q (if i ∈ A then t else 0) (hx i hi) hq
  have hleft : ∀ i, (if i ∈ A then t else 0) * x i -
      q * (exp (if i ∈ A then t else 0) - 1) =
      (if i ∈ A then t * x i - q * (exp t - 1) else 0) := by
    intro i
    split <;> simp
  simp_rw [hleft] at h
  have ha : s.filter (· ∈ A) = A := by
    ext i
    simp only [mem_filter]
    exact ⟨And.right, fun hi => ⟨hA hi, hi⟩⟩
  rw [← sum_filter, ha, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
    sum_add_distrib, sum_sub_distrib, hp, sum_const, nsmul_eq_mul, hu,
    sub_add_cancel] at h
  exact h

/-- A fixed proportion of the initial divergence remains available
    to control joint label discrepancy. -/
theorem reserve (a I z err : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1)
    (hz : 0 ≤ z) (he : 0 ≤ err) (hi : (1-a/4)*z - err ≤ I) :
    (1-a/2)*z + (a/4)*I ≤ I + err := by
  have h := mul_le_mul_of_nonneg_left hi (show 0 ≤ 1-a/4 by linarith)
  nlinarith [mul_nonneg (sq_nonneg a) hz, mul_nonneg ha he]

#print axioms first_match
#print axioms light_row
#print axioms tilt_atom
#print axioms list_bound
#print axioms reserve
end
end JointCharge
