import GridIsolation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Explicit error bounds for the single-site expansion in the boundary manuscript. -/
namespace Conditioning.Square
open Finset Real RandomGrid

noncomputable def remLog (t : ℝ) := Real.log (1 + t) - t + t^2 / 2

theorem rem_deriv {t : ℝ} (ht : -(1/2 : ℝ) ≤ t) :
    HasDerivAt remLog (t^2 / (1+t)) t := by
  have hp : 0 < 1+t := by linarith
  have h := ((((hasDerivAt_id' t).const_add 1).log hp.ne').sub (hasDerivAt_id' t)).add
    (((hasDerivAt_id' t).pow 2).div_const 2)
  convert h using 1
  field_simp
  ring

theorem rem_bounds {a b : ℝ} (ha : -(1/2 : ℝ) ≤ a) (hab : a ≤ b) :
    remLog a ≤ remLog b ∧ remLog b - remLog a ≤ (2/3)*(b^3-a^3) := by
  let D := Set.Ici (-(1/2 : ℝ))
  have hb : b ∈ D := ha.trans hab
  have hd : ∀ t ∈ D, HasDerivAt remLog (t^2 / (1+t)) t := fun _ ht => rem_deriv ht
  have mono : MonotoneOn remLog D := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have h : -(1/2 : ℝ) ≤ t := interior_subset ht
    rw [(hd t h).deriv]
    exact div_nonneg (sq_nonneg _) (by linarith)
  let f := fun t : ℝ => (2/3)*t^3 - remLog t
  have df : ∀ t ∈ D, HasDerivAt f (2*t^2 - t^2/(1+t)) t := by
    intro t ht
    convert ((((hasDerivAt_id' t).pow 3).const_mul (2/3 : ℝ)).sub (hd t ht)) using 1
    ring
  have mf : MonotoneOn f D := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun t ht => (df t ht).continuousAt.continuousWithinAt)
      (fun t ht => (df t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have h : -(1/2 : ℝ) ≤ t := interior_subset ht
    rw [(df t h).deriv,sub_nonneg,div_le_iff₀ (by linarith : 0 < 1+t)]
    nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 1+2*t by linarith)]
  have hm := mf ha hb hab
  unfold f at hm
  exact ⟨mono ha hb hab,by linarith⟩

variable {p : ℝ}

theorem factor_positive (hp : 0 ≤ p) (hu : p ≤ 1/2) (k : ℕ) :
    0 < factor p k := by
  have h : 0 < 1-p := by linarith
  unfold factor
  positivity

theorem factor_succ (p : ℝ) (k : ℕ) :
    factor p (k+1) = (1-p)^k * (1+k*p) := by
  simp only [factor,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ]
  ring

theorem line_error (hp : 0 ≤ p) (hu : p ≤ 1/2) (k : ℕ) :
    -(2/3)*p^3*(k:ℝ) ≤ Real.log (factor p k) + p^2 * (k.choose 2 : ℝ) ∧
    Real.log (factor p k) + p^2 * (k.choose 2 : ℝ) ≤ (2/3)*p^3*(k:ℝ)^3 := by
  cases k with
  | zero => norm_num [factor]
  | succ k =>
    have h : 0 < 1-p := by linarith
    have hk : 0 ≤ (k:ℝ)*p := by positivity
    have hm := rem_bounds (a := -p) (b := 0) (by linarith) (by linarith)
    have ht := rem_bounds (a := 0) (b := k*p) (by norm_num) hk
    have hz : remLog 0 = 0 := by norm_num [remLog]
    rw [hz] at hm ht
    have eq : Real.log (factor p (k+1)) + p^2 * ((k+1).choose 2 : ℝ) =
        k * remLog (-p) + remLog (k*p) := by
      rw [factor_succ, Real.log_mul (pow_pos h _).ne' (by positivity),Real.log_pow,
        Nat.cast_choose_two,Nat.cast_add,Nat.cast_one]
      unfold remLog
      rw [sub_eq_add_neg (1 : ℝ) p]
      ring
    rw [eq,Nat.cast_add,Nat.cast_one]
    constructor
    · linarith [mul_le_mul_of_nonneg_left hm.2 (Nat.cast_nonneg (α := ℝ) k),
        ht.1,show 0 ≤ p^3 by positivity]
    · have hpow := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) k)
        (show (k:ℝ) ≤ k+1 by linarith) 3
      linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) k) hm.1,
        ht.2,mul_le_mul_of_nonneg_left hpow (show 0 ≤ p^3 by positivity)]

/-- Applies to independent block tests with arbitrary finite block sizes. -/
theorem block_error {ι : Type*} (F : Finset ι) (m : ι → ℕ) (hp : 0 ≤ p) (hu : p ≤ 1/2) :
    -(2/3)*p^3*(∑ i ∈ F, (m i : ℝ)) ≤
      Real.log (∏ i ∈ F, factor p (m i)) + p^2 * (∑ i ∈ F, ((m i).choose 2 : ℝ)) ∧
    Real.log (∏ i ∈ F, factor p (m i)) + p^2 * (∑ i ∈ F, ((m i).choose 2 : ℝ)) ≤
      (2/3)*p^3*(∑ i ∈ F, (m i : ℝ)^3) := by
  rw [Real.log_prod _ _ (fun _ _ => (factor_positive hp hu _).ne'),
    mul_sum,mul_sum,← sum_add_distrib,mul_sum]
  exact ⟨sum_le_sum fun i _ => (line_error hp hu (m i)).1,
    sum_le_sum fun i _ => (line_error hp hu (m i)).2⟩

variable {n : ℕ}

noncomputable def siteProduct (x : Point n) (p : ℝ) :=
  ∏ L ∈ linesAt x, factor p L.card

def siteDegree (x : Point n) := ∑ L ∈ linesAt x, L.card.choose 2

noncomputable def thirdMoment (x : Point n) := ∑ L ∈ linesAt x, (L.card : ℝ)^3

theorem line_total (x : Point n) :
    (∑ L ∈ linesAt x, (L.card : ℝ)) = (n : ℝ)^2 - 1 := by
  obtain ⟨he,hd⟩ := partition x
  have h := congrArg Finset.card he
  rw [card_biUnion (by intro A ha B hb hne; exact hd A ha B hb hne),
    card_erase_of_mem (mem_univ _),card_univ] at h
  have hn : 1 ≤ n := by have := x.1.isLt; omega
  simp only [id,Point,Fintype.card_prod,Fintype.card_fin] at h
  rw [← Nat.cast_sum,h,Nat.cast_sub (by nlinarith : 1 ≤ n*n)]
  push_cast
  ring

theorem site_error (hp : 0 ≤ p) (hu : p ≤ 1/2) (x : Point n) :
    -(2/3)*p^3*((n:ℝ)^2-1) ≤ Real.log (siteProduct x p) + p^2 * siteDegree x ∧
    Real.log (siteProduct x p) + p^2 * siteDegree x ≤ (2/3)*p^3*thirdMoment x := by
  rw [← line_total x,siteDegree,Nat.cast_sum]
  exact block_error (linesAt x) Finset.card hp hu

noncomputable def isolateMass (n : ℕ) (p : ℝ) :=
  ∑ s ∈ (univ : Finset (Point n)).powerset,
    ((iso (triples n) s).card : ℝ) * bernWeight univ p s

noncomputable def degreeSum (n : ℕ) (p : ℝ) :=
  ∑ x : Point n, p * Real.exp (-(p^2) * siteDegree x)

theorem product_pos (hp : 0 ≤ p) (hu : p ≤ 1/2) (x : Point n) :
    0 < siteProduct x p := prod_pos fun _ _ => factor_positive hp hu _

theorem scaled_lower (hn : 0 < n) {c : ℝ} (hc : 0 ≤ c) (hu : c/n ≤ 1/2) :
    Real.exp (-(2/3)*c^3/n) * degreeSum n (c/n) ≤ isolateMass n (c/n) := by
  have hp : 0 ≤ c/n := by positivity
  have hnr : 0 < (n : ℝ) := by positivity
  rw [isolateMass,isolate_mean,degreeSum,mul_sum]
  apply sum_le_sum
  intro x _
  rw [mul_left_comm,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hp
  change _ ≤ siteProduct x (c/n)
  rw [← Real.le_log_iff_exp_le (product_pos hp hu x)]
  have h := (site_error hp hu x).1
  have he : -(2/3)*c^3/n = -(2/3)*(c/n)^3*(n:ℝ)^2 := by field_simp; ring
  rw [he]
  linarith [show 0 ≤ (c/n)^3 by positivity]

theorem scaled_upper (hn : 0 < n) {c C : ℝ} (hc : 0 ≤ c) (hu : c/n ≤ 1/2)
    (hm : ∀ x : Point n, thirdMoment x ≤ C * (n:ℝ)^3) :
    isolateMass n (c/n) ≤ Real.exp ((2/3)*c^3*C) * degreeSum n (c/n) := by
  have hp : 0 ≤ c/n := by positivity
  have hnr : 0 < (n : ℝ) := by positivity
  rw [isolateMass,isolate_mean,degreeSum,mul_sum]
  apply sum_le_sum
  intro x _
  rw [mul_left_comm (Real.exp _) (c/n),← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hp
  change siteProduct x (c/n) ≤ _
  rw [← Real.log_le_iff_le_exp (product_pos hp hu x)]
  have h := (site_error hp hu x).2
  have he : (2/3)*c^3*C = (2/3)*(c/n)^3*(C*(n:ℝ)^3) := by field_simp; ring
  rw [he]
  linarith [mul_le_mul_of_nonneg_left (hm x) (show 0 ≤ (2/3)*(c/n)^3 by positivity)]

end Conditioning.Square
