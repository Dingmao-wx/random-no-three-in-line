import BridgeLadder

/-! The cost of passing a count multiplier through the box average. -/
namespace Conditioning.Bridges
open Finset Real
noncomputable section
variable {ι X : Type*}

variable (A : Action ι X) {t : ℕ} {B : ℝ} {f : X → ℝ}

theorem box_sub (i : ι) (t : ℕ) (f g : X → ℝ) :
    box A i t (f-g) = box A i t f - box A i t g := by
  funext x
  simp only [box,Pi.smul_apply,Pi.sub_apply,run_eval,sum_sub_distrib,smul_sub]

theorem box_scale (i : ι) (t : ℕ) (b : ℝ) (f : X → ℝ) :
    box A i t (b • f) = b • box A i t f := by
  funext x
  simp only [box,Pi.smul_apply,run_eval,smul_eq_mul,← mul_sum]
  ring

theorem blur_sub (I : List ι) (t : ℕ) (f g : X → ℝ) :
    blur A I t (f-g) = blur A I t f - blur A I t g := by
  induction I with
  | nil => rfl
  | cons i I ih => rw [blur,ih,box_sub,blur,blur]

theorem blur_scale (I : List ι) (t : ℕ) (b : ℝ) (f : X → ℝ) :
    blur A I t (b • f) = b • blur A I t f := by
  induction I with
  | nil => rfl
  | cons i I ih => rw [blur,ih,box_scale,blur]

def Slow (A : Action ι X) (N : X → ℕ) :=
  ∀ i j x, |(N (A.go i j x):ℝ) - N x| ≤ j

def times (N : X → ℕ) (f : X → ℝ) (x : X) := (N x:ℝ)*f x

theorem box_comm {N : X → ℕ} (hn : Slow A N) (ht : 0 < t) (_hb : 0 ≤ B)
    (hf : Bounded f B) (i : ι) :
    Bounded (box A i t (times N f) - times N (box A i t f)) (t*B) := by
  intro x
  let g := times N f - (N x:ℝ) • f
  have he : (box A i t (times N f) - times N (box A i t f)) x = box A i t g x := by
    simp only [g,box_sub,box_scale,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,times]
  have hp : 0 < (t:ℝ) := by exact_mod_cast ht
  rw [he,box,Pi.smul_apply,smul_eq_mul,run_eval,abs_mul,abs_of_pos (inv_pos.mpr hp)]
  have h (j : ℕ) (hj : j ∈ range t) : |g (A.go i j x)| ≤ t*B := by
    simp only [g,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,times,← sub_mul,abs_mul]
    exact mul_le_mul ((hn i j x).trans (Nat.cast_le.mpr (mem_range.mp hj).le)) (hf _)
      (abs_nonneg _) hp.le
  have hh := (abs_sum_le_sum_abs ..).trans (sum_le_sum h)
  rw [sum_const,card_range,nsmul_eq_mul] at hh
  exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (inv_mul_cancel_left₀ hp.ne' _)

theorem blur_comm {N : X → ℕ} (hn : Slow A N) (ht : 0 < t) (hb : 0 ≤ B)
    (hf : Bounded f B) (I : List ι) :
    Bounded (blur A I t (times N f) - times N (blur A I t f)) (I.length*(t*B)) := by
  induction I with
  | nil => intro x; simp [blur]
  | cons i I ih =>
    have h := box_bound A i ht ih
    rw [box_sub] at h
    have h' := box_comm A hn ht hb (blur_bound A I ht hf) i
    intro x
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,Pi.sub_apply,blur,blur]
    exact (abs_sub_le _ _ _).trans (add_le_add (h x) (h' x))

end
end Conditioning.Bridges
