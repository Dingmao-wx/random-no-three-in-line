import EdgeEnsemble
import Mathlib.Algebra.Group.ForwardDiff

/-! Recovery of any fixed order of differences from a coarser mesh.
    Apply to any bounded real test of a signed measure. -/
namespace SliceLaw
open Finset
noncomputable section

theorem commute_steps (z : ℕ) :
    Function.Commute (fwdDiff 1 : (ℕ → ℝ) → ℕ → ℝ) (fwdDiff z) := by
  intro f
  funext k
  simp only [fwdDiff,show k+1+z=k+z+1 by omega]
  ring

theorem coarse_step (f : ℕ → ℝ) (k z q : ℕ) :
    (fwdDiff z)^[q+1] f k =
      ∑ i ∈ range z, (fwdDiff z)^[q] (fwdDiff 1 f) (k+i) := by
  rw [Function.iterate_succ_apply']
  simp_rw [← (commute_steps z).iterate_right q f]
  exact EdgeEnsemble.telescope _ _ _

theorem coarse_envelope (f : ℕ → ℝ) (k z q : ℕ) (c e : ℝ)
    (h : ∀ i ≤ q*z, |(fwdDiff 1)^[q] f (k+i)-c| ≤ e) :
    |(fwdDiff z)^[q] f k - (z:ℝ)^q*c| ≤ (z:ℝ)^q*e := by
  induction q generalizing f k with
  | zero => simpa using h 0 (by simp)
  | succ q ih =>
    have step (i : ℕ) (hi : i < z) :
        |(fwdDiff z)^[q] (fwdDiff 1 f) (k+i) - (z:ℝ)^q*c| ≤ (z:ℝ)^q*e := by
      apply ih
      intro j hj
      rw [add_assoc,← Function.iterate_succ_apply]
      exact h (i+j) (by rw [Nat.succ_mul]; omega)
    have bound := EdgeEnsemble.bounded_sum
      (fun i => (fwdDiff z)^[q] (fwdDiff 1 f) (k+i)-(z:ℝ)^q*c) z ((z:ℝ)^q*e) step
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_range] at bound
    rw [coarse_step,pow_succ',mul_assoc,mul_assoc]
    exact bound

theorem coarse_error (f : ℕ → ℝ) (k z q : ℕ) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ i < q*z, |(fwdDiff 1)^[q+1] f (k+i)| ≤ b) :
    |(fwdDiff z)^[q] f k - (z:ℝ)^q * (fwdDiff 1)^[q] f k| ≤
      (z:ℝ)^q * ((q*z:ℕ) * b) := by
  apply coarse_envelope
  intro i hi
  refine (EdgeEnsemble.shift ((fwdDiff 1)^[q] f) k i b ?_).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hb)
  intro j hj
  have v := h j (hj.trans_le hi)
  rw [Function.iterate_succ_apply'] at v
  exact v

theorem coarse_probe (f g : ℕ → ℝ) (k z q : ℕ) (e : ℝ)
    (h : ∀ i ≤ q, |f (k+i*z) - g (k+i*z)| ≤ e) :
    |(fwdDiff z)^[q] f k - (fwdDiff z)^[q] g k| ≤ 2^q * e := by
  induction q generalizing k with
  | zero => simpa using h 0 (by simp)
  | succ q ih =>
    have right := ih (k+z) (fun i hi => by
      simpa only [Nat.succ_mul,show k+(i*z+z)=k+z+i*z by omega] using
        h (i+1) (Nat.succ_le_succ hi))
    have left := ih k (fun i hi => h i (by omega))
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    simp only [fwdDiff]
    rw [sub_sub_sub_comm]
    have e2 : (2:ℝ)^q*e+2^q*e=2^(q+1)*e := by ring
    exact (abs_sub _ _).trans ((add_le_add right left).trans_eq e2)

theorem recover_order (f g : ℕ → ℝ) (k z q : ℕ) (b e : ℝ) (hb : 0 ≤ b)
    (h : ∀ i < q*z, |(fwdDiff 1)^[q+1] f (k+i)| ≤ b)
    (h0 : ∀ i ≤ q, |f (k+i*z) - g (k+i*z)| ≤ e) :
    |(z:ℝ)^q * (fwdDiff 1)^[q] f k - (fwdDiff z)^[q] g k| ≤
      (z:ℝ)^q * ((q*z:ℕ)*b) + 2^q*e := by
  have t := coarse_error f k z q b hb h
  rw [abs_sub_comm] at t
  exact (abs_sub_le _ _ _).trans (add_le_add t (coarse_probe f g k z q e h0))

end
end SliceLaw
