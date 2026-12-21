import RandomGrid.Blocking

/-! Heavy atoms in §4. The error constant 2 suffices for 1 < q ≤ 2.
The reference mass of each tag is at most 1/N. -/
namespace RandomGrid.Tagged
open Finset Real Coupling
noncomputable section

variable {ι : Type*}

def heavy (s : Finset ι) (p : ι → ℝ) (P : ℝ) :=
  ∑ j ∈ s, if P < p j then p j else 0

theorem heavy_point {p u c d N : ℝ} (hp : 0 ≤ p) (hu : 0 ≤ u)
    (hs : u = 0 → p = 0) (hne : 0 < N) (hb : u ≤ 1/N)
    (hc : 1 ≤ c) (hd : 0 ≤ d) :
    d * (if exp d / N < p then p else 0) ≤ c * term p u + c * u := by
  split
  next h =>
    have hp' := (div_pos (exp_pos _) hne).trans h
    have hu' := hu.lt_of_ne (fun hz => hp'.ne' (hs hz.symm))
    have he : exp d ≤ p/u := by
      apply (le_div_iff₀ hu').mpr
      simpa only [mul_one_div] using ((mul_le_mul_of_nonneg_left hb (exp_pos d).le).trans
        (by rw [mul_one_div]; exact h.le))
    have hl := (le_log_iff_exp_le (div_pos hp' hu')).mpr he
    have ht : d*p ≤ term p u := by
      rw [term,mul_comm d]
      exact mul_le_mul_of_nonneg_left hl hp
    exact le_add_of_le_of_nonneg
      (ht.trans (le_mul_of_one_le_left ((mul_nonneg hd hp).trans ht) hc))
      (mul_nonneg (zero_le_one.trans hc) hu)
  next =>
    have hh := D_nonneg hp hu hs
    rw [D] at hh
    rw [mul_zero,← mul_add,term]
    exact mul_nonneg (zero_le_one.trans hc) (by linarith)

theorem heavy_sum (s : Finset ι) (p c u : ι → ℝ) {d N : ℝ} (hn : 0 < N)
    (hp : ∀ j ∈ s, 0 ≤ p j) (hu : ∀ j ∈ s, 0 ≤ u j)
    (hs : ∀ j ∈ s, u j = 0 → p j = 0) (hb : ∀ j ∈ s, u j ≤ 1/N)
    (hc : ∀ j ∈ s, 1 ≤ c j ∧ c j ≤ 2) (hd : 0 ≤ d) (ht : ∑ j ∈ s, u j = 1) :
    d * heavy s p (exp d / N) ≤ info s p c u + 2 := by
  rw [heavy,mul_sum,info]
  have hh := sum_le_sum (s := s) (fun j hj => heavy_point (hp j hj) (hu j hj) (hs j hj)
    hn (hb j hj) (hc j hj).1 hd)
  rw [sum_add_distrib] at hh
  refine hh.trans (add_le_add le_rfl ?_)
  have he := sum_le_sum (s := s) (fun j hj =>
    mul_le_mul_of_nonneg_right (hc j hj).2 (hu j hj))
  rw [← mul_sum,ht,mul_one] at he
  exact he

variable {n k r i : ℕ} {q : ℝ}

theorem grid_prior_total (hn : 0 < n) (t : ℝ) :
    (∑ x ∈ alphabet (grid n), prior isRed t ((grid n).card:ℝ) x) = 1 := by
  have hp : (0:ℝ) < (grid n).card := by rw [grid_size]; positivity
  rw [alphabet,sum_product]
  simp only [Fintype.sum_bool,prior,isRed,if_true,Bool.false_eq_true,if_false,
    sum_const,nsmul_eq_mul]
  field_simp

theorem heavy_expect (hq : 1 < q) (h2 : q ≤ 2)
    (hs : 0 < overlapSum (grid n) (layer (grid n) k) r q)
    (hn : 0 < n) (hi : i < k) (hr : r ≤ k) {d : ℝ} (hd : 0 ≤ d) :
    let L := gridLaw hq hs
    let u : Letter n → ℝ := prior isRed ((r:ℝ)/k) ((grid n).card:ℝ)
    d * L.expect i (fun a => heavy (alphabet (grid n)) (L.nextProb a)
      (exp d / (grid n).card)) ≤ L.stepInfo isRed q u i + 2 := by
  let L := gridLaw hq hs
  let t := (r:ℝ)/k
  let u : Letter n → ℝ := prior isRed t ((grid n).card:ℝ)
  have hN : (0:ℝ) < (grid n).card := by rw [grid_size]; positivity
  have hk : 0 < k := Nat.zero_lt_of_lt hi
  have ht : t ∈ Set.Icc (0:ℝ) 1 := by
    have hk' : (0:ℝ) < k := by exact_mod_cast hk
    exact ⟨by unfold t; positivity,(div_le_one hk').mpr (by exact_mod_cast hr)⟩
  have hf := red_frequency grid_sub grid_card hk hq hs
  have hu (x : Letter n) : 0 ≤ u x := by
    unfold u prior
    split
    · exact div_nonneg ht.1 hN.le
    · exact div_nonneg (sub_nonneg.mpr ht.2) hN.le
  have hb (x : Letter n) : u x ≤ 1 / (grid n).card := by
    unfold u prior
    split
    · exact div_le_div_of_nonneg_right ht.2 hN.le
    · exact div_le_div_of_nonneg_right (by linarith [ht.1]) hN.le
  have hc (x : Letter n) : 1 ≤ coeff isRed q x ∧ coeff isRed q x ≤ 2 := by
    unfold coeff
    split <;> constructor <;> linarith
  have hh := L.expect_mono i
    (f := fun a => d * heavy (alphabet (grid n)) (L.nextProb a) (exp d / (grid n).card))
    (g := fun a => info (alphabet (grid n)) (L.nextProb a) (coeff isRed q) u + 2)
    (fun a ha _ => heavy_sum _ _ _ _ hN (fun _ _ => L.next_nn _ _) (fun x _ => hu x)
      (L.prior_support isRed hN hf i hi a ha) (fun x _ => hb x) (fun x _ => hc x)
      hd (grid_prior_total hn t))
  simp only [PrefixLaw.expect,mul_add,sum_add_distrib,mul_left_comm _ d,← mul_sum,
    ← sum_mul,L.normalized i hi.le,one_mul] at hh
  exact hh

end
end RandomGrid.Tagged
