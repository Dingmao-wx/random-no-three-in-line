import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Module.LinearMap.Basic

/-! Interval averages for commuting integer translations on an arbitrary state space. -/
namespace Conditioning.Bridges
open Finset Real
noncomputable section
variable {ι X : Type*}

structure Action (ι X : Type*) where
  go : ι → ℕ → X → X
  zero : ∀ i x, go i 0 x = x
  add : ∀ i a b x, go i a (go i b x) = go i (a+b) x
  commute : ∀ i j a b x, go i a (go j b x) = go j b (go i a x)

variable (A : Action ι X) {f : X → ℝ} {B D : ℝ} {r : ℕ}
def Bounded (f : X → ℝ) (B : ℝ) := ∀ x, |f x| ≤ B
def Slope (i : ι) (f : X → ℝ) (D : ℝ) := ∀ x, |f (A.go i 1 x) - f x| ≤ D
def move (i : ι) (j : ℕ) (f : X → ℝ) (x : X) := f (A.go i j x)
def run (i : ι) (r : ℕ) (f : X → ℝ) := ∑ j ∈ range r, move A i j f
def box (i : ι) (r : ℕ) (f : X → ℝ) := (r:ℝ)⁻¹ • run A i r f

theorem run_eval (i : ι) (t : ℕ) (f : X → ℝ) (x : X) :
    run A i t f x = ∑ j ∈ range t, f (A.go i j x) := by
  simp only [run,sum_apply,move]

theorem run_edge (i : ι) (t : ℕ) (f : X → ℝ) :
    move A i 1 (run A i t f) - run A i t f = move A i t f - f := by
  funext x
  have h := sum_range_succ' (fun j => f (A.go i j x)) t
  rw [sum_range_succ,A.zero] at h
  simp only [Pi.sub_apply,move,run_eval,A.add]
  linarith only [h]

theorem run_bound (i : ι) (t : ℕ) (hf : Bounded f B) :
    Bounded (run A i t f) (t*B) := by
  intro x
  rw [run_eval]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun _ _ => hf _).trans_eq ?_)
  rw [sum_const,card_range,nsmul_eq_mul]

theorem run_slope (i j : ι) (t : ℕ) (hf : Slope A j f D) :
    Slope A j (run A i t f) (t*D) := by
  intro x
  rw [run_eval,run_eval,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (le_trans (sum_le_sum (g := fun _ => D) ?_) ?_)
  · intro l _
    rw [A.commute]
    exact hf _
  rw [sum_const,card_range,nsmul_eq_mul]

theorem edge_slope (i : ι) (t : ℕ) (hf : Bounded f B) :
    Slope A i (run A i t f) (2*B) := by
  intro x
  have he := congrFun (run_edge A i t f) x
  simp only [Pi.sub_apply,move] at he
  rw [he,two_mul]
  exact (abs_sub ..).trans (add_le_add (hf _) (hf _))

theorem box_bound (i : ι) (hr : 0 < r) (hf : Bounded f B) :
    Bounded (box A i r f) B := by
  intro x
  rw [box,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (r:ℝ)⁻¹)]
  exact (mul_le_mul_of_nonneg_left (run_bound A i r hf x) (by positivity)).trans_eq
    (inv_mul_cancel_left₀ (by positivity) _)

theorem box_slope (i j : ι) (hr : 0 < r) (hf : Slope A j f D) :
    Slope A j (box A i r f) D := by
  intro x
  simp only [box,Pi.smul_apply,smul_eq_mul,← mul_sub,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (r:ℝ)⁻¹)]
  exact (mul_le_mul_of_nonneg_left (run_slope A i j r hf x) (by positivity)).trans_eq
    (inv_mul_cancel_left₀ (by positivity) _)

theorem box_edge (i : ι) (r : ℕ) (hf : Bounded f B) :
    Slope A i (box A i r f) (2*B/r) := by
  intro x
  simp only [box,Pi.smul_apply,smul_eq_mul,← mul_sub,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (r:ℝ)⁻¹)]
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (edge_slope A i r hf x) (by positivity)

end
end Conditioning.Bridges
