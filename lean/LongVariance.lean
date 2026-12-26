import LongLines

/-! The marks obtained by releasing short lines obey the same comparison budget. -/
namespace Conditioning.Square
open Finset Real Filter Topology RandomGrid RandomGrid.Scan Decouple Stein
noncomputable section
open scoped Classical
variable {n : ℕ} {p c C d μ : ℝ} {x y : Point n} (K : ℕ)

def longProb (p : ℝ) (x : Point n) := p * ∏ L ∈ longLines K x, factor p L.card

theorem longProduct_positive (hp : 0 ≤ p) (hu : p ≤ 1/2) (x : Point n) :
    0 < ∏ L ∈ longLines K x, factor p L.card :=
  prod_pos fun _ _ => factor_positive hp hu _

theorem long_positive (x : Point n) (hp : 0 < p) (hu : p ≤ 1/2) :
    0 < longProb K p x := mul_pos hp (longProduct_positive K hp.le hu x)

theorem long_out (p : ℝ) (s : Finset (Point n)) :
    (longScore K n).out p s = ∑ x, p * longTest K x s := by
  simp only [Score.out,Score.mass,longScore,long_fixed]

theorem long_total (n : ℕ) (p : ℝ) :
    (longScore K n).total p = ∑ x : Point n, longProb K p x := by
  simp only [Score.total,long_out,longProb,← long_mass,avg,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

theorem long_pair (x y : Point n) (hp : 0 < p) (hu : p ≤ 1/2) (hc : p*n ≤ C) :
    avg p univ (fun s => (p*longTest K x s)*(p*longTest K y s)) ≤
      longProb K p x * longProb K p y + longProb K p x *
        ((if x = y then p else 0) + longProb K p y * covWeight p C x y) := by
  have hC := (mul_nonneg hp.le (Nat.cast_nonneg (α := ℝ) n)).trans hc
  have hx := long_positive K x hp hu
  have hy := long_positive K y hp hu
  have hw := cov_weight_nonneg hp.le hC x y
  have he : avg p univ (fun s => (p*longTest K x s)*(p*longTest K y s)) =
      p^2 * avg p univ (fun s => longTest K x s * longTest K y s) := by
    rw [avg,avg,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [he]
  by_cases hxy : x = y
  · subst y
    have hh : (fun s => longTest K x s * longTest K x s) = longTest K x := by
      funext s; unfold longTest test; split <;> norm_num
    rw [hh,long_mass K p,if_pos rfl,show p^2 * (∏ L ∈ longLines K x, factor p L.card) = longProb K p x * p by
      unfold longProb; ring]
    exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (by positivity)) hx.le)
  · have h := (Decouple.compare univ hp.le (by linarith : p < 1)
      (fun s => test_pos (Capped (longLines K x)) s) (fun s => test_pos (Capped (longLines K y)) s)
      (long_anti K x) (long_anti K y) (long_support K x) (long_support K y)).2
    change avg p univ (fun s => longTest K x s * longTest K y s) ≤
      _ * (avg p univ (longTest K x) * avg p univ (longTest K y)) at h
    rw [long_mass K p,long_mass K p] at h
    have hl := mul_pos (longProduct_positive K hp.le hu x) (longProduct_positive K hp.le hu y)
    refine (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right
      (budget_exp hxy hp hu hc) hl.le)) (sq_nonneg p)).trans_eq ?_
    rw [if_neg hxy,zero_add,longProb,longProb]
    ring

theorem long_expand (n : ℕ) (p : ℝ) :
    (longScore K n).spread p =
      (∑ x : Point n, ∑ y : Point n, avg p univ (fun s => (p*longTest K x s)*(p*longTest K y s))) -
      ((longScore K n).total p)^2 := by
  rw [Score.spread,avg_center p ((longScore K n).total p) ((longScore K n).out p) rfl]
  congr 1
  simp only [avg,long_out,sq,sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem long_variance (hp : 0 < p) (hu : p ≤ 1/2)
    (hc : p*n ≤ C) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ x : Point n, longProb K p x ≤ B) :
    (longScore K n).spread p ≤ (longScore K n).total p * (p + B * (1 + covCost C * errorRow n p)) := by
  have hC := (mul_nonneg hp.le (Nat.cast_nonneg (α := ℝ) n)).trans hc
  have hv (x : Point n) := (long_positive K x hp hu).le
  have he : (longScore K n).total p = ∑ x : Point n, longProb K p x := long_total K n p
  rw [long_expand,he,sq,sum_mul_sum,← sum_sub_distrib,sum_mul]
  refine sum_le_sum fun x hx => ?_
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ y : Point n, longProb K p x * ((if x = y then p else 0) + B * covWeight p C x y) := by
      refine sum_le_sum fun y _ => ?_
      refine (sub_le_iff_le_add'.mpr (long_pair K x y hp hu hc)).trans ?_
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (hb y) (cov_weight_nonneg hp.le hC x y))) (hv x)
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib,sum_ite_eq,if_pos hx,← mul_sum]
      refine mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left ?_ hB)) (hv x)
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ (univ : Finset (Point n)))
        (fun _ _ _ => cov_weight_nonneg hp.le hC ..)).trans (cov_row x hp.le hC)

end
end Conditioning.Square
