import Truncation
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Complex.ExponentialBounds

/-! Elementary one-sided tail estimates for the Poisson Stein equation. -/
namespace Conditioning.Stein
open Finset Real Filter Topology
noncomputable section
variable {μ : ℝ} {k j : ℕ}

theorem pm_pos (hm : 0 < μ) (k : ℕ) : 0 < poissonMass μ k := by
  unfold poissonMass
  positivity

theorem pm_step (μ : ℝ) (k : ℕ) :
    (↑(k+1) : ℝ)*poissonMass μ (k+1) = μ * poissonMass μ k := by
  unfold poissonMass
  rw [Nat.factorial_succ,pow_succ,Nat.cast_mul]
  field_simp
  ring

theorem lower_mode (hm : 0 < μ) (hk : (k:ℝ) ≤ μ) (hj : j ≤ k) :
    poissonMass μ j ≤ poissonMass μ k := by
  induction k, hj using Nat.le_induction with
  | base => exact le_rfl
  | succ i hi ih =>
    have h : (i:ℝ) ≤ μ := by push_cast at hk; linarith
    refine (ih h).trans ?_
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < ↑(i+1) by positivity)
    rw [pm_step]
    exact mul_le_mul_of_nonneg_right hk (pm_pos hm _).le

theorem upper_mode (hm : 0 < μ) (hk : μ ≤ k) (hj : k ≤ j) :
    poissonMass μ j ≤ poissonMass μ k := by
  induction j, hj using Nat.le_induction with
  | base => exact le_rfl
  | succ i hi ih =>
    refine le_trans ?_ ih
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < ↑(i+1) by positivity)
    rw [pm_step]
    exact mul_le_mul_of_nonneg_right (hk.trans (by exact_mod_cast hi.trans (Nat.le_succ i)))
      (pm_pos hm _).le

theorem flux (μ : ℝ) (k : ℕ) :
    (∑ i ∈ range (k+1), (μ-i)*poissonMass μ i) = μ * poissonMass μ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih,sub_mul,pm_step]
    ring

theorem near_budget (hm : 0 < μ) (k m : ℕ) (ht : (m:ℝ) ≤ 2*√μ) (N : ℕ) :
    (∑ j ∈ range N, if j < m then √μ * poissonMass μ k else 0) ≤ 2 * (μ * poissonMass μ k) := by
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hb : ((range N).filter fun j => j < m).card ≤ m := by
    simpa using card_le_card (show ((range N).filter fun j => j < m) ⊆ range m from
      fun _ h => mem_range.mpr (mem_filter.mp h).2)
  have hp := pm_pos hm k
  refine (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hb).trans ht)
    (show 0 ≤ √μ * poissonMass μ k by positivity)).trans_eq ?_
  rw [← mul_assoc, mul_assoc (2:ℝ),Real.mul_self_sqrt hm.le,mul_assoc]

theorem left_flux (hm : 1 ≤ μ) (hk : (k:ℝ) ≤ μ) :
    √μ * (∑ i ∈ range (k+1), poissonMass μ i) ≤ 3*(μ * poissonMass μ k) := by
  have hp : 0 < μ := by linarith
  have ht : (↑⌈√μ⌉₊:ℝ) ≤ 2*√μ := by
    linarith [Nat.ceil_lt_add_one (Real.sqrt_nonneg μ), Real.one_le_sqrt.mpr hm]
  refine le_trans ?_ ((add_le_add (flux μ k).le (near_budget hp k _ ht (k+1))).trans_eq
    (show μ * poissonMass μ k + 2 * (μ * poissonMass μ k) = _ by ring))
  rw [← sum_range_reflect (poissonMass μ),← sum_range_reflect
    (fun i : ℕ => (μ-i)*poissonMass μ i),mul_sum,← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  have hl : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [Nat.add_sub_cancel,Nat.cast_sub hl]
  have hz := pm_pos hp (k-j)
  split
  · refine le_add_of_nonneg_of_le (mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j]) hz.le)
      (mul_le_mul_of_nonneg_left (lower_mode hp hk (Nat.sub_le ..)) (by positivity))
  · rename_i h
    rw [add_zero]
    have h' := le_of_not_gt (mt Nat.lt_ceil.mpr h)
    exact mul_le_mul_of_nonneg_right (by linarith) hz.le

theorem right_flux (hm : 0 < μ) (hk : μ ≤ k) :
    √μ * (1-∑ i ∈ range (k+1), poissonMass μ i) ≤ 3*(μ * poissonMass μ k) := by
  have hp := (hasSum_nat_add_iff' (k+1)).mpr (poisson_total μ)
  have ha := (hasSum_nat_add_iff' (k+1)).mpr (poisson_first μ)
  have hh := ha.sub (hp.mul_left μ)
  have he : μ - ∑ i ∈ range (k+1), (i:ℝ)*poissonMass μ i -
      μ*(1-∑ i ∈ range (k+1), poissonMass μ i) = μ*poissonMass μ k := by
    have h := flux μ k
    simp only [sub_mul,sum_sub_distrib,← mul_sum] at h
    linarith
  rw [he] at hh
  let m := ⌊√μ⌋₊
  have ht : (m:ℝ) ≤ 2*√μ := (Nat.floor_le (Real.sqrt_nonneg _)).trans (by linarith [Real.sqrt_nonneg μ])
  rw [show 3*(μ * poissonMass μ k) = μ * poissonMass μ k + 2*(μ * poissonMass μ k) by ring]
  apply le_of_tendsto_of_tendsto (hp.mul_left (√μ)).tendsto_sum_nat
    (hh.tendsto_sum_nat.add_const (2*(μ*poissonMass μ k)))
  refine Eventually.of_forall fun N => le_trans ?_ (add_le_add le_rfl (near_budget hm k m ht N))
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [← sub_mul]
  have hz := pm_pos hm (j+(k+1))
  have hl : (k:ℝ) ≤ ↑(j+(k+1)) := by exact_mod_cast (Nat.le_succ k).trans (Nat.le_add_left _ _)
  split
  · exact le_add_of_nonneg_of_le (mul_nonneg (sub_nonneg.mpr (hk.trans hl)) hz.le)
      (mul_le_mul_of_nonneg_left (upper_mode hm hk (by omega)) (by positivity))
  · rename_i h
    rw [add_zero]
    have h' : √μ < (j:ℝ)+1 := by
      have hmj : (m:ℝ) ≤ j := Nat.cast_le.mpr (le_of_not_gt h)
      exact (Nat.lt_floor_add_one (√μ)).trans_le (by change (m:ℝ)+1 ≤ _; linarith)
    apply mul_le_mul_of_nonneg_right _ hz.le
    push_cast
    linarith

end
end Conditioning.Stein
