import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The one-coordinate estimate for Lemma 5. A direct logarithmic
tangent bound also covers zero-probability branches and q = 1. -/
namespace RandomGrid.Coupling
open Real
noncomputable section

def bit (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p
@[simp] theorem bit_true (p : ℝ) : bit p true = p := rfl
@[simp] theorem bit_false (p : ℝ) : bit p false = 1-p := rfl

theorem bit_nn {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (b : Bool) : 0 ≤ bit p b := by
  cases b
  · exact sub_nonneg.mpr hp.2
  · exact hp.1

theorem bit_sum (p : ℝ) : ∑ b : Bool, bit p b = 1 := by
  simp [Fintype.sum_bool]

/-- t b is the probability of the remaining event on branch b. -/
structure Split (p : ℝ) (t : Bool → ℝ) (P : ℝ) : Prop where
  prob : p ∈ Set.Icc (0:ℝ) 1
  nn : ∀ b, 0 ≤ t b
  mass : ∑ b : Bool, bit p b * t b = P
  pos : 0 < P

def posterior (p : ℝ) (t : Bool → ℝ) (P : ℝ) (b : Bool) := bit p b * t b / P
def gap (p : ℝ) (t : Bool → ℝ) (P : ℝ) :=
  -log P + ∑ b : Bool, posterior p t P b * log (t b)

variable {p q P Q u : ℝ} {t v : Bool → ℝ}

theorem Split.post_nn (h : Split p t P) (b : Bool) : 0 ≤ posterior p t P b :=
  div_nonneg (mul_nonneg (bit_nn h.prob b) (h.nn b)) h.pos.le

theorem Split.post_sum (h : Split p t P) : ∑ b : Bool, posterior p t P b = 1 := by
  simp only [posterior, div_eq_mul_inv, ← Finset.sum_mul, h.mass, mul_inv_cancel₀ h.pos.ne']

theorem Split.positive_branch (h : Split p t P) {b : Bool} (hb : 0 < posterior p t P b) :
    0 < t b := by
  rcases (h.nn b).eq_or_lt with he | he
  · simp [posterior, ← he] at hb
  · exact he

private theorem tangent {w x : ℝ} (hw : 0 ≤ w) (hx : 0 ≤ x) (hP : 0 < P) (c : ℝ) :
    w*x/P * (1 + c + log P - log x) ≤ w * exp c := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, mul_zero, zero_div, zero_mul]
    exact mul_nonneg hw (exp_pos _).le
  have e := Real.log_le_sub_one_of_pos (show 0 < P * exp c / x by positivity)
  rw [Real.log_div (by positivity) h.ne', Real.log_mul hP.ne' (exp_pos c).ne',
      Real.log_exp] at e
  calc
    _ ≤ w*x/P * (P * exp c / x) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by field_simp; ring

theorem Split.tilt (h : Split p t P) (c : ℝ) :
    c * posterior p t P true + p * (1 - exp c) ≤ gap p t P := by
  have ha : posterior p t P true * (1 + c + log P - log (t true)) ≤ p * exp c :=
    tangent h.prob.1 (h.nn true) h.pos c
  have hb : posterior p t P false * (1 + 0 + log P - log (t false)) ≤ (1-p) * exp 0 :=
    tangent (sub_nonneg.mpr h.prob.2) (h.nn false) h.pos 0
  rw [exp_zero] at hb
  have hs := h.post_sum
  rw [Fintype.sum_bool] at hs
  unfold gap
  rw [Fintype.sum_bool]
  linarith [congrArg (fun a : ℝ => a * log P) hs]

theorem Split.gap_nn (h : Split p t P) : 0 ≤ gap p t P := by
  simpa using h.tilt 0

theorem exp_margin (hu : 2 ≤ u) : (1+u) * exp (-u) ≤ 2/3 := by
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  have h := pow_le_pow_left₀ (show 0 ≤ u/3+1 by linarith) (Real.add_one_le_exp (u/3)) 3
  rw [← Real.exp_nat_mul, show (↑(3:ℕ) : ℝ)*(u/3) = u by norm_num; ring] at h
  have h₂ := sq_nonneg (u-2)
  have h₃ := mul_nonneg (show 0 ≤ u-2 by linarith) h₂
  linarith

theorem mismatch (hp : Split p t P) (hq : Split q v Q)
    (hu : 2 ≤ u) (hsep : exp (2*u)*p ≤ q) :
    max (posterior p t P true - posterior q v Q true) 0 ≤
      gap p t P / (u-1) + 3 * exp (-u) * gap q v Q := by
  have h₁ : 0 ≤ gap p t P / (u-1) := div_nonneg hp.gap_nn (by linarith)
  have h₂ : 0 ≤ 3 * exp (-u) * gap q v Q :=
    mul_nonneg (by positivity) hq.gap_nn
  refine max_le ?_ (add_nonneg h₁ h₂)
  by_cases h : exp u * p ≤ posterior p t P true
  · have he : posterior p t P true ≤ gap p t P / (u-1) := by
      rw [le_div_iff₀ (by linarith : 0 < u-1)]
      linarith [hp.tilt u, hp.prob.1]
    linarith [hq.post_nn true]
  by_cases h' : posterior p t P true ≤ posterior q v Q true
  · linarith
  have ha : posterior p t P true ≤ exp (-u) * q := by
    have he := mul_le_mul_of_nonneg_left hsep (exp_pos (-u)).le
    rw [← mul_assoc, ← exp_add, show -u + 2*u = u by ring] at he
    exact (le_of_not_ge h).trans he
  have hb : q/3 ≤ gap q v Q := by
    have hlow := mul_le_mul_of_nonneg_left ((le_of_not_ge h').trans ha)
      (show 0 ≤ u by linarith)
    linarith [hq.tilt (-u), mul_le_mul_of_nonneg_right (exp_margin hu) hq.prob.1]
  linarith [mul_le_mul_of_nonneg_left hb (exp_pos (-u)).le, hq.post_nn true]

end
end RandomGrid.Coupling
