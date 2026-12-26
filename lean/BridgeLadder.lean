import BridgeAdvance

/-! A bounded number of large jumps replaces any dependence on the logarithm of the width. -/
namespace Conditioning.Bridges
open Finset Real
noncomputable section
variable {ι X : Type*}
variable {A : Action ι X} {P : (X → ℝ) →ₗ[ℝ] ℝ} {I : List ι} {z : ι}
  {a b c E : ℝ} {t r : ℕ}

def factor (s : ℕ) : ℕ → ℝ
  | 0 => 0
  | k+1 => 3 + 6*s*factor s k

theorem factor_nn (s k : ℕ) : 0 ≤ factor s k := by
  induction k with
  | zero => simp [factor]
  | succ k ih => rw [factor]; positivity

theorem rung (h : Balance A P z I a b c) (hr : 0 < r) (ht : 0 < t)
    (hw : ∀ i ∈ I, Window A P i r E) (he : 0 ≤ E) {u : ℝ} (hu : 0 ≤ u)
    (hl : toll a b c t r ≤ u) :
    ∀ i ∈ z::I, Window A P i t (3*u + 6*I.length*E) := by
  have hv := vertical h hr hw t
  have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) I.length) he
  intro i hi j hj f hf
  rcases List.mem_cons.mp hi with hi|hi
  · subst i
    exact (hv j hj f hf).trans (by linarith only [hl,hu,hn])
  exact (horizontal h hr ht hw hv i hi j hj f hf).trans (by linarith only [hl])

theorem ladder (h : Balance A P z I a b c) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht : 0 < t) {B : ℕ} (hB : 0 < B) (k : ℕ) (hk : t ≤ B^k) :
    ∀ i ∈ z::I, Window A P i t (factor I.length k * (a*t+2*b+2*c*B)) := by
  let u := a*t + 2*b + 2*c*B
  have hu : 0 ≤ u := by unfold u; positivity
  have hh (j : ℕ) : ∀ i ∈ z::I, Window A P i (min t (B^j)) (factor I.length j * u) := by
    induction j with
    | zero =>
      intro i _ l hl f _
      have he : l = 0 := by rw [pow_zero] at hl; omega
      have hz : move A i l f = f := by funext x; rw [move,he,A.zero]
      rw [hz,sub_self,abs_zero,factor,zero_mul]
    | succ j ih =>
      let r := min t (B^j)
      let v := min t (B^(j+1))
      have hr : 0 < r := lt_min ht (by positivity)
      have hv : 0 < v := lt_min ht (by positivity)
      have he : v ≤ B*r := by
        unfold v r
        rw [mul_min,pow_succ']
        exact min_le_min (Nat.le_mul_of_pos_left _ hB) le_rfl
      have hc' : (v:ℝ)*(2/(r:ℝ)) ≤ 2*B := by
        rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
        have hh : (v:ℝ) ≤ B*(r:ℝ) := by exact_mod_cast he
        linarith only [hh]
      have hcost : toll a b c v r ≤ u := by
        have h' : (v:ℝ) ≤ t := Nat.cast_le.mpr (min_le_left ..)
        unfold toll u
        linarith only [mul_le_mul_of_nonneg_left h' ha,mul_le_mul_of_nonneg_left hc' hc]
      have hh := rung h hr hv (fun i hi => ih i (List.mem_cons_of_mem _ hi))
        (mul_nonneg (factor_nn ..) hu) hu hcost
      rw [factor,add_mul,mul_assoc (6*(I.length:ℝ))]
      exact hh
  simpa only [min_eq_left hk,u] using hh k

theorem ladder_blur (h : Balance A P z I a b c) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht : 0 < t) {B : ℕ} (hB : 0 < B) (k : ℕ) (hk : t ≤ B^k)
    {f : X → ℝ} (hf : Bounded f 1) :
    |P (blur A (z::I) t f) - P f| ≤
      (I.length+1:ℝ) * (factor I.length k * (a*t+2*b+2*c*B)) := by
  simpa only [List.length_cons,Nat.cast_add,Nat.cast_one] using
    blur_gap A P (z::I) ht (ladder h ha hb hc ht hB k hk) hf

end
end Conditioning.Bridges
