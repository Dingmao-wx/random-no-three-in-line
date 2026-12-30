import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The bounded test in Theorem 4.3 of the isolation spectrum manuscript.
Each list entry is a clock that fails to ring with probability q.
The starting finset records the clocks that have already rung. -/
namespace IsolationSpectrum
noncomputable section
open Finset

variable {κ ι : Type*} [DecidableEq κ]

def av (q : ℝ) (f : Finset κ → ℝ) : List κ → Finset κ → ℝ
  | [], s => f s
  | x :: xs, s => q * av q f xs s + (1-q) * av q f xs (insert x s)

variable {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1)
variable {f g : Finset κ → ℝ}

include hq hu in
theorem av_le (xs : List κ) (s : Finset κ) (h : ∀ a, f a ≤ g a) :
    av q f xs s ≤ av q g xs s := by
  induction xs generalizing s with
  | nil => exact h s
  | cons x xs ih =>
    simp only [av]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih s) hq)
      (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.mpr hu))

theorem av_const (q c : ℝ) (xs : List κ) (s : Finset κ) :
    av q (fun _ => c) xs s = c := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [av, ih]; ring

include hq hu in
theorem av_mono (xs : List κ) (hf : Monotone f) : Monotone (av q f xs) := by
  induction xs with
  | nil => exact hf
  | cons x xs ih =>
    intro a b hab
    simp only [av]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih hab) hq)
      (mul_le_mul_of_nonneg_left (ih (insert_subset_insert x hab)) (sub_nonneg.mpr hu))

include hq hu in
theorem association (xs : List κ) (s : Finset κ) (hf : Monotone f) (hg : Monotone g) :
    av q f xs s * av q g xs s ≤ av q (fun a => f a * g a) xs s := by
  induction xs generalizing s with
  | nil => exact le_rfl
  | cons x xs ih =>
    have he : s ≤ insert x s := subset_insert _ _
    have h := mul_nonneg (mul_nonneg hq (sub_nonneg.mpr hu))
      (mul_nonneg (sub_nonneg.mpr (av_mono hq hu xs hf he))
                  (sub_nonneg.mpr (av_mono hq hu xs hg he)))
    simp only [av]
    apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left (ih s) hq)
      (mul_le_mul_of_nonneg_left (ih (insert x s)) (sub_nonneg.mpr hu)))
    linarith only [h]

def live (D a : Finset κ) : ℝ := if Disjoint a D then 1 else 0

def fair (D a : Finset κ) : ℝ := 1 - live D a / 2

theorem fair_bounds (D a : Finset κ) : 1/2 ≤ fair D a ∧ fair D a ≤ 1 := by
  unfold fair live
  split <;> norm_num

theorem fair_mono (D : Finset κ) : Monotone (fair D) := by
  intro a b hab
  unfold fair live
  by_cases h : Disjoint b D
  · rw [if_pos h, if_pos (h.mono_left hab)]
  · rw [if_neg h]; split <;> norm_num

def allFair (D : ι → Finset κ) (R : Finset ι) (a : Finset κ) :=
  ∏ i ∈ R, fair (D i) a

theorem all_mono (D : ι → Finset κ) (R : Finset ι) : Monotone (allFair D R) := by
  intro a b hab
  exact prod_le_prod (fun i _ => (by norm_num : (0:ℝ) ≤ 1/2).trans (fair_bounds (D i) a).1)
    (fun i _ => fair_mono (D i) hab)

include hq hu in
theorem av_lower (xs : List κ) (s D : Finset κ) :
    1/2 ≤ av q (fair D) xs s := by
  rw [← av_const q (1/2) xs s]
  exact av_le hq hu xs s (fun a => (fair_bounds D a).1)

include hq hu in
theorem product_lower (xs : List κ) (s : Finset κ) (D : ι → Finset κ) (R : Finset ι) :
    (∏ i ∈ R, av q (fair (D i)) xs s) ≤ av q (allFair D R) xs s := by
  classical
  induction R using Finset.induction_on with
  | empty =>
    have hh : allFair D ∅ = fun _ => 1 := by funext a; simp [allFair]
    rw [hh, av_const, prod_empty]
  | @insert i R hi ih =>
    have h : allFair D (insert i R) = fun a => fair (D i) a * allFair D R a := by
      funext a
      simp only [allFair, prod_insert hi]
    rw [h, prod_insert hi]
    exact (mul_le_mul_of_nonneg_left ih
      ((by norm_num : (0:ℝ) ≤ 1/2).trans (av_lower hq hu xs s _))).trans
      (association hq hu xs s (fair_mono _) (all_mono D R))

def hits (D : Finset κ) : List κ → ℕ
  | [] => 0
  | x :: xs => if x ∈ D then hits D xs + 1 else hits D xs

theorem live_formula (q : ℝ) (D : Finset κ) (xs : List κ) (s : Finset κ) :
    av q (live D) xs s = live D s * q ^ hits D xs := by
  induction xs generalizing s with
  | nil => simp [av, hits]
  | cons x xs ih =>
    simp only [av, ih, hits]
    by_cases hx : x ∈ D
    · have hh : live D (insert x s) = 0 := by
        simp [live, Finset.disjoint_insert_left, hx]
      rw [if_pos hx, hh, pow_succ]
      ring
    · have hh : live D (insert x s) = live D s := by
        simp [live, Finset.disjoint_insert_left, hx]
      rw [if_neg hx, hh]
      ring

theorem both_live (D E s : Finset κ) :
    live D s * live E s = live (D ∪ E) s := by
  simp only [live, Finset.disjoint_union_right]
  split_ifs <;> simp_all

theorem fair_formula (q : ℝ) (D : Finset κ) (xs : List κ) (s : Finset κ) :
    av q (fair D) xs s = 1 - av q (live D) xs s / 2 := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [av, ih]; ring

theorem both_formula (q : ℝ) (D E : Finset κ) (xs : List κ) (s : Finset κ) :
    av q (fun a => fair D a * fair E a) xs s =
      1 - av q (live D) xs s / 2 - av q (live E) xs s / 2 +
          av q (live (D ∪ E)) xs s / 4 := by
  induction xs generalizing s with
  | nil =>
    simp only [av, fair, ← both_live]
    ring
  | cons x xs ih => simp only [av, ih]; ring

theorem pair_gap (q : ℝ) (D E : Finset κ) (xs : List κ) :
    av q (fun a => fair D a * fair E a) xs ∅ -
      av q (fair D) xs ∅ * av q (fair E) xs ∅ =
      (q ^ hits (D ∪ E) xs - q ^ (hits D xs + hits E xs)) / 4 := by
  simp only [both_formula, fair_formula, live_formula, pow_add]
  simp [live]
  ring

theorem mono_pair (D E : Finset κ) :
    Monotone (fun a => fair D a * fair E a) := by
  intro a b hab
  have h : (0:ℝ) ≤ 1/2 := by norm_num
  exact mul_le_mul (fair_mono D hab) (fair_mono E hab)
    (h.trans (fair_bounds E a).1) (h.trans (fair_bounds D b).1)

include hq hu in
theorem bounded_test (xs : List κ) (D E : Finset κ) (A : ι → Finset κ) (R : Finset ι) :
    (1/2:ℝ) ^ R.card * ((q ^ hits (D ∪ E) xs - q ^ (hits D xs + hits E xs)) / 4)
    ≤ av q (fun a => (fair D a * fair E a) * allFair A R a) xs ∅ -
       av q (fair D) xs ∅ * av q (fair E) xs ∅ *
         (∏ i ∈ R, av q (fair (A i)) xs ∅) := by
  let P := ∏ i ∈ R, av q (fair (A i)) xs ∅
  let C := av q (fun a => fair D a * fair E a) xs ∅
  let B := av q (fair D) xs ∅ * av q (fair E) xs ∅
  have hpos : (0:ℝ) ≤ 1/2 := by norm_num
  have h₁ : B ≤ C := association hq hu xs ∅ (fair_mono D) (fair_mono E)
  have h₂ : 0 ≤ C := (mul_nonneg (hpos.trans (av_lower hq hu xs ∅ D))
    (hpos.trans (av_lower hq hu xs ∅ E))).trans h₁
  have h₃ : (1/2:ℝ)^R.card ≤ P := by
    calc
      _ = ∏ _i ∈ R, (1/2:ℝ) := by rw [prod_const]
      _ ≤ _ := prod_le_prod (fun _ _ => hpos) (fun i _ => av_lower hq hu xs ∅ (A i))
  rw [← pair_gap q D E xs]
  calc
    _ ≤ P * (C-B) := mul_le_mul_of_nonneg_right h₃ (sub_nonneg.mpr h₁)
    _ = C * P - B * P := by ring
    _ ≤ _ := sub_le_sub
      ((mul_le_mul_of_nonneg_left (product_lower hq hu xs ∅ A R) h₂).trans
        (association hq hu xs ∅ (mono_pair D E) (all_mono A R))) le_rfl

theorem hits_identity (D E : Finset κ) (xs : List κ) :
    hits D xs + hits E xs = hits (D ∪ E) xs + hits (D ∩ E) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [hits, mem_union, mem_inter]
    by_cases hd : x ∈ D <;> by_cases he : x ∈ E <;> simp [hd, he] <;> omega

/-- Any shared clock forces a strict gap, regardless of the remaining isolates. -/
theorem shared_strict (hq' : 0 < q) (hu' : q < 1)
    (xs : List κ) (D E : Finset κ) (A : ι → Finset κ) (R : Finset ι)
    (h : 0 < hits (D ∩ E) xs) :
    av q (fair D) xs ∅ * av q (fair E) xs ∅ *
         (∏ i ∈ R, av q (fair (A i)) xs ∅) <
    av q (fun a => (fair D a * fair E a) * allFair A R a) xs ∅ := by
  have hh : q ^ (hits D xs + hits E xs) < q ^ hits (D ∪ E) xs := by
    rw [hits_identity D E xs, pow_add]
    exact mul_lt_of_lt_one_right (pow_pos hq' _)
      (pow_lt_one₀ hq'.le hu' (Nat.ne_of_gt h))
  have hb := bounded_test hq'.le hu'.le xs D E A R
  apply sub_pos.mp
  exact lt_of_lt_of_le (mul_pos (by positivity) (div_pos (sub_pos.mpr hh) (by norm_num))) hb

end
end IsolationSpectrum
