import PencilRows
import IsolateWindow

/-! Finite comparison for the second factorial moment on arbitrary grid regions. -/
namespace Conditioning.Square
open Finset Real RandomGrid RandomGrid.Scan Decouple
noncomputable section
open scoped Classical

variable {n : ℕ} {x y z : Point n} {I : Finset (Point n)} {p C : ℝ}

def siteProb (p : ℝ) (x : Point n) := p * siteProduct x p

def covCost (C : ℝ) := 4*(1+C) * Real.exp (4*(1+C)*(C+18*C^3))

theorem relative_error {u v r b : ℝ} (hu : 0 < u) (hv : 0 < v)
    (h : |log (u/v)| ≤ r) (hr : r ≤ b) :
    |u-v| ≤ v * (r * Real.exp b) := by
  have hz := div_pos hu hv
  have hl := abs_le.mp h
  have h₀ := (abs_nonneg _).trans h
  have hb := Real.exp_le_exp.mpr (hl.2.trans hr)
  rw [Real.exp_log hz] at hb
  have he := Real.add_one_le_exp (log (u/v))
  rw [Real.exp_log hz] at he
  have he' := Real.add_one_le_exp (-log (u/v))
  rw [Real.exp_neg,Real.exp_log hz] at he'
  have h₁ := mul_le_mul_of_nonneg_right he' hz.le
  rw [inv_mul_cancel₀ hz.ne'] at h₁
  have h₂ : u/v - 1 ≤ r * Real.exp b := by
    have h₃ := mul_le_mul_of_nonneg_right hl.2 hz.le
    linarith [mul_le_mul_of_nonneg_left hb h₀]
  have h₄ : 1-u/v ≤ r * Real.exp b := by
    have h₅ : 1 ≤ Real.exp b := Real.one_le_exp_iff.mpr (h₀.trans hr)
    linarith [mul_le_mul_of_nonneg_left h₅ h₀]
  have h₆ := mul_le_mul_of_nonneg_left h₂ hv.le
  have h₇ := mul_le_mul_of_nonneg_left h₄ hv.le
  rw [mul_sub,mul_div_cancel₀ _ hv.ne'] at h₆ h₇
  rw [abs_le]
  constructor <;> linarith

theorem legal_pair (x y : Point n) : RandomGrid.Legal {x,y} := by
  intro a ha b hb c hc hab hbc hac
  simp only [mem_insert,mem_singleton] at ha hb hc
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;> contradiction

theorem pair_value (hxy : x ≠ y) (p : ℝ) :
    pairSum {x,y} (pairError p) = pairError p x y := by
  rw [pair_insert (show x ∉ ({y} : Finset _) by simpa using hxy) (fun j => pair_error_symm p j x)]
  simp [pairSum]

theorem covariance (hxy : x ≠ y) (hp : 0 < p) (hu : p ≤ 1/2) (hc : p*n ≤ C) :
    |jointMass {x,y} p - siteProb p x * siteProb p y| ≤
      siteProb p x * (siteProb p y * (covCost C * pairError p x y)) := by
  have hC := (mul_nonneg hp.le (Nat.cast_nonneg (α := ℝ) n)).trans hc
  obtain ⟨hj,he⟩ := pencil_log_compare (legal_pair x y) hp hu hc
  rw [pair_value hxy] at he
  have h := relative_error hj (separate_pos {x,y} hp hu) he
    (mul_le_mul_of_nonneg_left (pair_error_max x y hp.le hc)
      (show 0 ≤ 4*(1+C) by positivity))
  have hs : separateMass {x,y} p = siteProb p x * siteProb p y := by
    simp [separateMass,siteProb,hxy]
    ring
  rw [hs] at h
  refine h.trans_eq ?_
  unfold covCost
  ring

def regionSecond (R : Finset (Point n)) (p : ℝ) :=
  ∑ s ∈ (univ : Finset (Point n)).powerset,
    ((R ∩ iso (triples n) s).card:ℝ)^2 * bernWeight univ p s

theorem region_second (R : Finset (Point n)) (p : ℝ) :
    regionSecond R p = ∑ x ∈ R, ∑ y ∈ R, jointMass {x,y} p := by
  unfold regionSecond jointMass
  simp_rw [prob_sum,sum_filter]
  simp_rw [sum_comm (s := R) (t := (univ : Finset (Point n)).powerset)]
  apply sum_congr rfl
  intro s _
  have h (x : Point n) :
      (∑ y ∈ R, if ({x,y} : Finset _) ⊆ iso (triples n) s then bernWeight univ p s else 0) =
        if x ∈ iso (triples n) s then
          ((R ∩ iso (triples n) s).card:ℝ) * bernWeight univ p s else 0 := by
    by_cases hx : x ∈ iso (triples n) s
    · simp only [insert_subset_iff,singleton_subset_iff,hx,true_and,if_true]
      rw [← sum_filter,show R.filter (fun y => y ∈ iso (triples n) s) = R ∩ iso (triples n) s by
        ext; simp,sum_const,nsmul_eq_mul]
    · simp [insert_subset_iff,hx]
  simp_rw [h]
  rw [← sum_filter,show R.filter (fun y => y ∈ iso (triples n) s) = R ∩ iso (triples n) s by
    ext; simp,sum_const,nsmul_eq_mul,sq,mul_assoc]

def regionVariance (R : Finset (Point n)) (p : ℝ) :=
  ∑ s ∈ (univ : Finset (Point n)).powerset,
    (((R ∩ iso (triples n) s).card:ℝ) - regionMean R p)^2 * bernWeight univ p s

theorem region_variance (R : Finset (Point n)) (p : ℝ) :
    regionVariance R p = regionSecond R p - (regionMean R p)^2 := by
  let f := fun s : Finset (Point n) => ((R ∩ iso (triples n) s).card:ℝ)
  let μ := regionMean R p
  unfold regionVariance
  calc
    _ = ∑ s ∈ (univ : Finset (Point n)).powerset, ((f s)^2 * bernWeight univ p s -
        2*μ*(f s * bernWeight univ p s) + μ^2 * bernWeight univ p s) := by
      apply sum_congr rfl
      intro s _
      dsimp [f,μ]
      ring
    _ = _ := by
      rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,bern_total]
      change regionSecond R p - 2*μ*μ + μ^2*1 = regionSecond R p - μ^2
      ring

theorem joint_single (x : Point n) (p : ℝ) : jointMass {x} p = siteProb p x := by
  rw [jointMass,prob_sum,siteProb,siteProduct]
  simpa only [singleton_subset_iff] using site_mass p x

theorem siteProb_pos (x : Point n) (hp : 0 < p) (hu : p ≤ 1/2) :
    0 < siteProb p x := mul_pos hp (product_pos hp.le hu x)

theorem covCost_pos (hC : 0 ≤ C) : 0 < covCost C := by
  unfold covCost
  positivity

def covWeight (p C : ℝ) (x y : Point n) :=
  (if x = y then (1:ℝ) else 0) + covCost C * pairError p x y

theorem cov_weight_nonneg (hp : 0 ≤ p) (hC : 0 ≤ C) (x y : Point n) :
    0 ≤ covWeight p C x y := by
  unfold covWeight
  exact add_nonneg (by split <;> norm_num)
    (mul_nonneg (covCost_pos hC).le (pair_error_nonneg hp ..))

theorem cov_row (x : Point n) (hp : 0 ≤ p) (hC : 0 ≤ C) :
    (∑ y, covWeight p C x y) ≤ 1 + covCost C * errorRow n p := by
  unfold covWeight
  rw [sum_add_distrib,sum_ite_eq,if_pos (mem_univ x),← mul_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (pair_error_row x hp) (covCost_pos hC).le)

theorem cov_entry (x y : Point n) (hp : 0 < p) (hu : p ≤ 1/2) (hc : p*n ≤ C) :
    |jointMass {x,y} p - siteProb p x * siteProb p y - (if x = y then siteProb p x else 0)| ≤
      siteProb p x * (siteProb p y * covWeight p C x y) := by
  by_cases he : x = y
  · subst y
    have hC := (mul_nonneg hp.le (Nat.cast_nonneg (α := ℝ) n)).trans hc
    have hv := siteProb_pos x hp hu
    have hw : 1 ≤ covWeight p C x x := by
      rw [covWeight,if_pos rfl]
      exact le_add_of_nonneg_right (mul_nonneg (covCost_pos hC).le (pair_error_nonneg hp.le ..))
    rw [if_pos rfl,pair_eq_singleton,joint_single,sub_right_comm,sub_self,zero_sub,abs_neg,
      abs_of_pos (mul_pos hv hv)]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hv.le hw) hv.le
  · rw [if_neg he,sub_zero,covWeight,if_neg he,zero_add]
    exact covariance he hp hu hc

theorem region_var_error (R : Finset (Point n)) (hp : 0 < p) (hu : p ≤ 1/2)
    (hc : p*n ≤ C) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ x : Point n, siteProb p x ≤ B) :
    |regionVariance R p - regionMean R p| ≤
      regionMean R p * (B * (1 + covCost C * errorRow n p)) := by
  have hC := (mul_nonneg hp.le (Nat.cast_nonneg (α := ℝ) n)).trans hc
  have he : regionVariance R p - regionMean R p =
      ∑ x ∈ R, ∑ y ∈ R, (jointMass {x,y} p - siteProb p x * siteProb p y -
        (if x = y then siteProb p x else 0)) := by
    rw [region_variance,region_second,region_mean,sq,sum_mul_sum,← sum_sub_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro x hx
    rw [sum_sub_distrib,sum_sub_distrib,sum_ite_eq,if_pos hx]
    rfl
  rw [he,region_mean,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro x _
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ y ∈ R, siteProb p x * (B * covWeight p C x y) := by
      apply sum_le_sum
      intro y _
      exact (cov_entry x y hp hu hc).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hb y) (cov_weight_nonneg hp.le hC ..)) (siteProb_pos x hp hu).le)
    _ ≤ _ := by
      rw [← mul_sum,← mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((sum_le_sum_of_subset_of_nonneg (subset_univ R) (fun _ _ _ =>
          cov_weight_nonneg hp.le hC ..)).trans (cov_row x hp.le hC)) hB) (siteProb_pos x hp hu).le

end
end Conditioning.Square
