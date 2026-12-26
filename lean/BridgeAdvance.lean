import BoxAverage

/-! First smooth the distinguished direction, then all count directions. -/
namespace Conditioning.Bridges
open Finset Real
noncomputable section
variable {ι X : Type*}

def Balance (A : Action ι X) (P : (X → ℝ) →ₗ[ℝ] ℝ) (z : ι) (I : List ι) (a b c : ℝ) :=
  ∀ i ∈ z::I, ∀ (f : X → ℝ) (H V W : ℝ), 0 ≤ H → 0 ≤ V → 0 ≤ W →
    Bounded f H → Slope A z f V → (∀ j ∈ I, Slope A j f W) →
    |P (move A i 1 f) - P f| ≤ a*H + b*V + c*W

variable {A : Action ι X} {P : (X → ℝ) →ₗ[ℝ] ℝ} {I : List ι} {z : ι}
  {a b c E : ℝ} {t r : ℕ}

def toll (a b c : ℝ) (t r : ℕ) := a*t + b*2 + c*(t*(2/(r:ℝ)))

theorem vertical (h : Balance A P z I a b c)
    (hr : 0 < r) (hw : ∀ i ∈ I, Window A P i r E) (t : ℕ) :
    Window A P z t (toll a b c t r + 2*(I.length*E)) := by
  intro j hj f hf
  refine triangle_shift A P z j (blur A I r) (fun _ hg => blur_gap A P I hr hw hg)
    (move_blur ..) hf ?_
  let g := blur A I r f
  have hg : Bounded g 1 := blur_bound A I hr hf
  have hd (i) (hi : i ∈ I) : Slope A i g (2/(r:ℝ)) := by
    simpa only [mul_one] using blur_edge A I hr hf i hi
  have hu : Bounded (run A z j g) (t:ℝ) := by
    intro x
    exact (run_bound A z j hg x).trans (by rw [mul_one]; exact Nat.cast_le.mpr hj.le)
  have hs (i) (hi : i ∈ I) : Slope A i (run A z j g) (t*(2/(r:ℝ))) :=
    fun x => (run_slope A z i j (hd i hi) x).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj.le) (by positivity))
  have hh := h z (by simp) _ t 2 (t*(2/(r:ℝ))) (by positivity) (by norm_num) (by positivity)
    hu (by simpa using edge_slope A z j hg) hs
  rw [← map_sub,run_edge,map_sub] at hh
  exact hh

theorem horizontal (h : Balance A P z I a b c) (hr : 0 < r) (ht : 0 < t)
    (hw : ∀ i ∈ I, Window A P i r E) {F : ℝ} (hz : Window A P z t F)
    (i : ι) (hi : i ∈ I) :
    Window A P i t (toll a b c t r + 2*F + 2*(I.length*E)) := by
  intro j hj f hf
  refine triangle_shift A P i j (blur A I r) (fun _ hg => blur_gap A P I hr hw hg)
    (move_blur ..) hf ?_
  have hf' := blur_bound A I hr hf
  refine triangle_shift A P i j (box A z t) (fun _ hg => box_gap A P ht hz hg)
    (move_box ..) hf' ?_
  let g := box A z t (blur A I r f)
  have hg : Bounded g 1 := box_bound A z ht hf'
  have hd (l) (hl : l ∈ I) : Slope A l g (2/(r:ℝ)) := by
    apply box_slope A z l ht
    simpa only [mul_one] using blur_edge A I hr hf l hl
  have hu : Bounded (run A i j g) (t:ℝ) := by
    intro x
    exact (run_bound A i j hg x).trans (by rw [mul_one]; exact Nat.cast_le.mpr hj.le)
  have hv : Slope A z (run A i j g) 2 := by
    intro x
    refine (run_slope A i z j (box_edge A z t hf') x).trans ?_
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj.le)
      (by positivity : 0 ≤ (2:ℝ)*1/t)).trans_eq (by rw [mul_one,mul_div_cancel₀ _ (by positivity)])
  have hs (l) (hl : l ∈ I) : Slope A l (run A i j g) (t*(2/(r:ℝ))) :=
    fun x => (run_slope A i l j (hd l hl) x).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj.le) (by positivity))
  have hh := h i (List.mem_cons_of_mem _ hi) _ t 2 (t*(2/(r:ℝ))) (by positivity) (by norm_num) (by positivity)
    hu hv hs
  rw [← map_sub,run_edge,map_sub] at hh
  exact hh

end
end Conditioning.Bridges
