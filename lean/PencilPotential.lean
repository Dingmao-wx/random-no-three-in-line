import CoreComparison
import RegionalVariance

/-! The insertion potential counts eligible sites, including occupied ones. -/
namespace Conditioning.Square
open Finset Real Filter Topology RandomGrid RandomGrid.Scan Decouple Stein
noncomputable section
open scoped Classical
variable {n : ℕ} {p c C d μ : ℝ} {x y : Point n}

theorem eligible_pencil (x : Point n) : eligible (triples n) x = pencil x := by
  funext s
  simp only [eligible,pencil,test,iso_iff,mem_insert_self,true_and,cap_insert]

theorem number_mean (R : Finset (Point n)) (p : ℝ) :
    avg p univ (fun s => (number (triples n) R s:ℝ)) = regionMean R p := by
  rw [avg,regionMean]
  exact sum_congr rfl fun _ _ => mul_comm ..

theorem potential_mean (R : Finset (Point n)) (p : ℝ) :
    avg p univ (potential (triples n) R p) = regionMean R p := by
  rw [← mean_identity,number_mean]

theorem budget_exp (hxy : x ≠ y) (hp : 0 < p) (hu : p ≤ 1/2) (hc : p*n ≤ C) :
    Real.exp (Decouple.budget p univ (anchors x) (anchors y)) ≤ 1 + covWeight p C x y := by
  have hC := (mul_nonneg hp.le (Nat.cast_nonneg (α := ℝ) n)).trans hc
  have he := pair_error_nonneg hp.le x y
  let r := 4*(1+C)*pairError p x y
  have hr : 0 ≤ r := by unfold r; positivity
  have hb : Decouple.budget p univ (anchors x) (anchors y) ≤ r := by
    refine (anchor_bound hxy hp.le hu hc).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) he
  have hm := mul_le_mul_of_nonneg_left (pair_error_max x y hp.le hc)
    (show 0 ≤ 4*(1+C) by positivity)
  have ht := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hm) hr
  have h₁ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-r)) (Real.exp_pos r).le
  rw [Real.exp_neg,inv_mul_cancel₀ (Real.exp_pos _).ne'] at h₁
  refine (Real.exp_le_exp.mpr hb).trans ?_
  rw [covWeight,if_neg hxy,zero_add,covCost]
  change r * Real.exp r ≤ _ at ht
  have eq : 4*(1+C)*Real.exp (4*(1+C)*(C+18*C^3))*pairError p x y =
      r * Real.exp (4*(1+C)*(C+18*C^3)) := by unfold r; ring
  rw [eq]
  linarith only [ht,h₁]

theorem potential_pair (x y : Point n) (hp : 0 < p) (hu : p ≤ 1/2) (hc : p*n ≤ C) :
    avg p univ (fun s => (p*pencil x s)*(p*pencil y s)) ≤
      siteProb p x * siteProb p y + siteProb p x *
        ((if x = y then p else 0) + siteProb p y * covWeight p C x y) := by
  have hC := (mul_nonneg hp.le (Nat.cast_nonneg (α := ℝ) n)).trans hc
  have hx := siteProb_pos x hp hu
  have hy := siteProb_pos y hp hu
  have hw := cov_weight_nonneg hp.le hC x y
  have he : avg p univ (fun s => (p*pencil x s)*(p*pencil y s)) =
      p^2 * avg p univ (fun s => pencil x s * pencil y s) := by
    rw [avg,avg,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [he]
  by_cases hxy : x = y
  · subst y
    have hh : (fun s => pencil x s * pencil x s) = pencil x := by
      funext s; unfold pencil test; split <;> norm_num
    rw [hh,pencil_mean hp,if_pos rfl,show p^2 * siteProduct x p = siteProb p x * p by
      unfold siteProb; ring]
    exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (by positivity)) hx.le)
  · have h := (Decouple.compare univ hp.le (by linarith : p < 1)
      (fun s => test_pos (Capped (linesAt x)) s) (fun s => test_pos (Capped (linesAt y)) s)
      (pencil_anti x) (pencil_anti y) (pencil_support x) (pencil_support y)).2
    change avg p univ (fun s => pencil x s * pencil y s) ≤
      _ * (avg p univ (pencil x) * avg p univ (pencil y)) at h
    rw [pencil_mean hp,pencil_mean hp] at h
    have hl := mul_pos (product_pos hp.le hu x) (product_pos hp.le hu y)
    refine (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right
      (budget_exp hxy hp hu hc) hl.le)) (sq_nonneg p)).trans_eq ?_
    rw [if_neg hxy,zero_add,siteProb,siteProb]
    ring

def potentialVar (R : Finset (Point n)) (p : ℝ) :=
  avg p univ (fun s => (regionMean R p - potential (triples n) R p s)^2)

theorem potential_expand (R : Finset (Point n)) (p : ℝ) :
    potentialVar R p =
      (∑ x ∈ R, ∑ y ∈ R, avg p univ (fun s => (p*pencil x s)*(p*pencil y s))) -
      (regionMean R p)^2 := by
  let f := potential (triples n) R p
  let a := regionMean R p
  have he : avg p univ (fun s => (f s)^2) =
      ∑ x ∈ R, ∑ y ∈ R, avg p univ (fun s => (p*pencil x s)*(p*pencil y s)) := by
    simp only [avg,f,potential,eligible_pencil,sq,sum_mul_sum]
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [← he]
  have ha : avg p univ f = a := potential_mean R p
  calc
    _ = avg p univ (fun s => (f s)^2) - 2*a * avg p univ f +
        avg p (univ : Finset (Point n)) (fun _ => a^2) := by
      rw [potentialVar,avg,avg,avg,avg,mul_sum,← sum_sub_distrib,← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by unfold f a; ring
    _ = _ := by rw [ha,avg_const]; unfold a; ring

end
end Conditioning.Square
