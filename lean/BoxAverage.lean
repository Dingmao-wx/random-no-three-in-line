import BoxShift

/-! A product of forward averages has a separate slope bound in each direction. -/
namespace Conditioning.Bridges
open Finset Real
noncomputable section
variable {ι X : Type*}
variable (A : Action ι X) (P : (X → ℝ) →ₗ[ℝ] ℝ) {f : X → ℝ} {B D E : ℝ} {r : ℕ}

def blur : List ι → ℕ → (X → ℝ) → X → ℝ
  | [], _, f => f
  | i::I, r, f => box A i r (blur I r f)

theorem blur_bound (I : List ι) (hr : 0 < r) (hf : Bounded f B) :
    Bounded (blur A I r f) B := by
  induction I with
  | nil => exact hf
  | cons i I ih => exact box_bound A i hr ih

theorem blur_edge (I : List ι) (hr : 0 < r) (hf : Bounded f B) :
    ∀ i ∈ I, Slope A i (blur A I r f) (2*B/r) := by
  induction I with
  | nil => simp
  | cons j I ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl|h
    · exact box_edge A i r (blur_bound A I hr hf)
    · exact box_slope A j i hr (ih i h)

theorem move_box (i j : ι) (a r : ℕ) (f : X → ℝ) :
    move A i a (box A j r f) = box A j r (move A i a f) := by
  funext x
  simp only [move,box,Pi.smul_apply,run_eval]
  exact congrArg ((r:ℝ)⁻¹ • ·) (sum_congr rfl fun _ _ => congrArg f (A.commute ..))

theorem move_blur (i : ι) (a : ℕ) (I : List ι) (r : ℕ) (f : X → ℝ) :
    move A i a (blur A I r f) = blur A I r (move A i a f) := by
  induction I with
  | nil => rfl
  | cons j I ih => rw [blur,move_box,ih,blur]

def Window (i : ι) (r : ℕ) (E : ℝ) :=
  ∀ j < r, ∀ g, Bounded g 1 → |P (move A i j g) - P g| ≤ E

theorem box_gap {i : ι} (hr : 0 < r) (hw : Window A P i r E)
    (hf : Bounded f 1) : |P (box A i r f) - P f| ≤ E := by
  have hp : 0 < (r:ℝ) := by exact_mod_cast hr
  have he : P (box A i r f) - P f =
      (r:ℝ)⁻¹ * ∑ j ∈ range r, (P (move A i j f) - P f) := by
    rw [box,run,map_smul,map_sum,smul_eq_mul,sum_sub_distrib,sum_const,card_range,
      nsmul_eq_mul,mul_sub,inv_mul_cancel_left₀ hp.ne']
  rw [he,abs_mul,abs_of_pos (inv_pos.mpr hp)]
  have hb := (abs_sum_le_sum_abs ..).trans (sum_le_sum
    (fun j hj => hw j (mem_range.mp hj) f hf))
  rw [sum_const,card_range,nsmul_eq_mul] at hb
  exact (mul_le_mul_of_nonneg_left hb (inv_pos.mpr hp).le).trans_eq
    (inv_mul_cancel_left₀ hp.ne' _)

theorem blur_gap (I : List ι) (hr : 0 < r) (hw : ∀ i ∈ I, Window A P i r E)
    (hf : Bounded f 1) : |P (blur A I r f) - P f| ≤ I.length * E := by
  induction I with
  | nil => simp [blur]
  | cons i I ih =>
    rw [blur,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact (abs_sub_le _ _ _).trans (add_le_add
      (box_gap A P hr (hw i (by simp)) (blur_bound A I hr hf))
      (ih (fun j h => hw j (List.mem_cons_of_mem _ h))))

theorem triangle_shift (i : ι) (a : ℕ) (L : (X → ℝ) → (X → ℝ))
    (hL : ∀ g, Bounded g 1 → |P (L g) - P g| ≤ E)
    (hm : move A i a (L f) = L (move A i a f)) (hf : Bounded f 1)
    {u : ℝ} (h : |P (move A i a (L f)) - P (L f)| ≤ u) :
    |P (move A i a f) - P f| ≤ u + 2*E := by
  have h₁ := hL (move A i a f) (fun _ => hf _)
  have h₂ := hL f hf
  rw [hm] at h
  rw [abs_le] at h₁ h₂ h ⊢
  constructor <;> linarith only [h₁,h₂,h]

end
end Conditioning.Bridges
