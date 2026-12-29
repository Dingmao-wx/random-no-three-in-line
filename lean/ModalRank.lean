import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! Finite inequalities for comparison at one atom of an integer statistic.
    No independence assumption is imposed on the actual observations. -/
namespace ModalRank
open Finset
noncomputable section

def cut (k r : ℤ) (a : ℝ) : ℝ := if k < r then a else 0

def hit (k r : ℤ) (a : ℝ) : ℝ := if r = k then a else 0

def failed (k r s : ℤ) : ℝ :=
  if s ≠ r+1 ∧ (r = k ∨ r = k+1) then 1 else 0

theorem crossing (k r s : ℤ) (a b : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hm : |s-r| ≤ 1) :
    |cut k s b - cut k r a - hit k r a| ≤ |b-a| + failed k r s := by
  have h1 : |cut k s b - cut k s a| ≤ |b-a| := by
    unfold cut
    split
    · exact le_rfl
    · simp
  have h2 : |cut k s a - cut k r a - hit k r a| ≤ failed k r s := by
    rw [abs_le] at hm
    unfold cut hit failed
    rw [abs_le]
    split_ifs <;> first | omega | constructor <;> linarith
  calc
    _ = |(cut k s b - cut k s a) + (cut k s a - cut k r a - hit k r a)| := by
      congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add h1 h2)

variable {ι : Type*}

theorem flux_estimate (E : Finset ι) (r s : ι → ℤ) (a b w : ι → ℝ) (k : ℤ)
    (ha : ∀ i ∈ E, 0 ≤ a i ∧ a i ≤ 1)
    (hw : ∀ i ∈ E, 0 ≤ w i) (hm : ∀ i ∈ E, |s i-r i| ≤ 1) :
    |(∑ i ∈ E, w i * (cut k (s i) (b i) - cut k (r i) (a i))) -
      ∑ i ∈ E, w i * hit k (r i) (a i)| ≤
    ∑ i ∈ E, w i * (|b i-a i| + failed k (r i) (s i)) := by
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i hi
  rw [← mul_sub, abs_mul, abs_of_nonneg (hw i hi)]
  exact mul_le_mul_of_nonneg_left
    (crossing _ _ _ _ _ (ha i hi).1 (ha i hi).2 (hm i hi)) (hw i hi)

theorem compare_cuts {x y F G L e d : ℝ} (hF : |F-L*x| ≤ e)
    (hG : |G-L*y| ≤ e) (hFG : |F-G| ≤ d) :
    |L*(x-y)| ≤ 2*e+d := by
  rw [abs_le] at *
  constructor <;> linarith

theorem atom_from_interval (b p : ℕ → ℝ) (q e d : ℝ) (T : ℕ)
    (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hb : ∀ i < T, |b i-b 0| ≤ e) (hp : ∀ i < T, |p i-p 0| ≤ e)
    (h : |∑ i ∈ range T, (b i - p i*q)| ≤ d) :
    (T:ℝ) * |b 0-p 0*q| ≤ d + T * (2*e) := by
  have aux : |∑ i ∈ range T, ((b 0-p 0*q) - (b i-p i*q))| ≤ T * (2*e) := by
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _i ∈ range T, 2*e := by
        apply sum_le_sum
        intro i hi
        have h1 := hb i (mem_range.mp hi)
        have h2 := hp i (mem_range.mp hi)
        have h3 : |(p i-p 0)*q| ≤ e := by
          rw [abs_mul, abs_of_nonneg hq]
          exact (mul_le_of_le_one_right (abs_nonneg _) hq').trans h2
        rw [abs_le] at h1 h3 ⊢
        constructor <;> linarith
      _ = _ := by simp
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at aux
  rw [abs_le] at h aux
  rcases le_total 0 (b 0-p 0*q) with hp0|hp0
  · rw [abs_of_nonneg hp0]; linarith
  · rw [abs_of_nonpos hp0]; linarith

/-- Binary conditional averages, evaluated at either actual observation. -/
theorem square_step (b p x y : ℝ) (hb : b = 0 ∨ b = 1) :
    (b*x+(1-b)*y)^2 - (p*x+(1-p)*y)^2 =
      p*(1-p)*(x-y)^2 + (b-p)*(x-y)*(x+y) := by
  rcases hb with h|h <;> rw [h] <;> ring

/-- The drift of the stopped square pays for the omitted part.
    w is arbitrary nonnegative mass on paths in the chosen rank interval.
    The two centred tests are u and v.  R is the telescoping remainder. -/
theorem local_energy (S : Finset ι) (w f g R u v A : ι → ℝ)
    (U d e : ℝ) (hU : 1 < U)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hg : ∀ i ∈ S, 0 ≤ g i ∧ g i ≤ 1)
    (hlin : ∀ i ∈ S, g i - f i = u i)
    (hsq : ∀ i ∈ S, A i/2 + v i ≤ (g i)^2 - (f i)^2)
    (hstop : ∀ i ∈ S, (U-1)*|R i| ≤ A i)
    (hu : |∑ i ∈ S, w i*u i| ≤ d)
    (hv : |∑ i ∈ S, w i*v i| ≤ e) :
    |∑ i ∈ S, w i*(g i + R i - f i)| ≤
      d + 2*((∑ i ∈ S, w i) + e)/(U-1) := by
  have henergy : (U-1) * (∑ i ∈ S, |w i*R i|) +
      2 * (∑ i ∈ S, w i*v i) ≤ 2 * ∑ i ∈ S, w i := by
    simp only [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    rw [abs_mul, abs_of_nonneg (hw i hi)]
    have hx : (U-1)*|R i| + 2*v i ≤ 2 := by
      nlinarith [hstop i hi, hsq i hi, sq_nonneg (f i),
        (hg i hi).1, (hg i hi).2]
    linarith [mul_le_mul_of_nonneg_left hx (hw i hi)]
  have hr : |∑ i ∈ S, w i*R i| ≤ 2*((∑ i ∈ S, w i) + e)/(U-1) := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply (le_div_iff₀ (sub_pos.mpr hU)).mpr
    linarith [(abs_le.mp hv).1]
  have he : (∑ i ∈ S, w i*(g i + R i - f i)) =
      (∑ i ∈ S, w i*u i) + ∑ i ∈ S, w i*R i := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [← hlin i hi]
    ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add hu hr)

/-- Given the included suffixes of one path, the conditional averages
    before and after the update give the required drift after summation. -/
theorem stopped_squares (S : Finset ι) (b p x y : ι → ℝ)
    (hb : ∀ i ∈ S, b i = 0 ∨ b i = 1)
    (hp : ∀ i ∈ S, 0 ≤ p i ∧ p i ≤ 1/2) :
    (∑ i ∈ S, p i*(x i-y i)^2)/2 +
      (∑ i ∈ S, (b i-p i)*(x i-y i)*(x i+y i)) ≤
      ∑ i ∈ S, ((b i*x i+(1-b i)*y i)^2 - (p i*x i+(1-p i)*y i)^2) := by
  rw [div_eq_mul_inv, sum_mul, ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rw [square_step _ _ _ _ (hb i hi)]
  have h := mul_nonneg (mul_nonneg (hp i hi).1 (sub_nonneg.mpr (hp i hi).2))
    (sq_nonneg (x i-y i))
  linarith

/-- A finite conditional version. The strip event has probability at most T times
    the largest atom. The atom of interest is at least a fixed fraction of it. -/
theorem conditional_at_atom (b p : ℕ → ℝ) (q e d U a P : ℝ) (T : ℕ)
    (ht : 0 < T) (ha : 0 < a) (hP : 0 < P)
    (hm : a * P ≤ p 0) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hb : ∀ i < T, |b i-b 0| ≤ e) (hp : ∀ i < T, |p i-p 0| ≤ e)
    (h : |∑ i ∈ range T, (b i - p i*q)| ≤ d + 2*(T*P+d)/(U-1)) :
    |b 0 / p 0 - q| ≤
      (d + 2*(T*P+d)/(U-1) + T*(2*e)) / (T * (a * P)) := by
  have hp0 := lt_of_lt_of_le (mul_pos ha hP) hm
  have ht' : (0:ℝ) < T := by exact_mod_cast ht
  have hloc := atom_from_interval b p q e (d + 2*(T*P+d)/(U-1)) T hq hq' hb hp h
  have heq : (b 0 / p 0 - q) * p 0 = b 0 - p 0*q := by
    rw [sub_mul, div_mul_cancel₀ _ hp0.ne', mul_comm q]
  apply (le_div_iff₀ (mul_pos ht' (mul_pos ha hP))).mpr
  calc
    _ ≤ |b 0 / p 0 - q| * (T * p 0) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm ht'.le) (abs_nonneg _)
    _ = T * |b 0 - p 0*q| := by
      rw [← heq, abs_mul, abs_of_pos hp0]; ring
    _ ≤ _ := hloc

end
end ModalRank
