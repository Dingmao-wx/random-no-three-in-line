import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Uniform comparison of binary testing gains, one statistic class at a time. -/
noncomputable section
namespace Reconstruction
open Finset
variable {ι : Type*} (s : Finset ι)

/-- Absolute variation lost on merging a single class. -/
def loss (f : ι → ℝ) := (∑ i ∈ s, |f i|) - |∑ i ∈ s, f i|

theorem loss_nonneg (f : ι → ℝ) : 0 ≤ loss s f :=
  sub_nonneg.mpr (abs_sum_le_sum_abs _ _)

theorem loss_change (f g : ι → ℝ) :
    |loss s f - loss s g| ≤ 2 * ∑ i ∈ s, |f i - g i| := by
  have h : abs ((∑ i ∈ s, |f i|) - ∑ i ∈ s, |g i|) ≤ ∑ i ∈ s, |f i - g i| := by
    rw [← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => abs_abs_sub_abs_le _ _)
  have k : abs (|∑ i ∈ s, f i| - |∑ i ∈ s, g i|) ≤ ∑ i ∈ s, |f i - g i| := by
    refine (abs_abs_sub_abs_le _ _).trans ?_
    rw [← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  unfold loss
  exact abs_le.mpr (by constructor <;> linarith [abs_le.mp h, abs_le.mp k])

def shift (d h : ι → ℝ) (t : ℝ) (i : ι) := d i + t * h i

def tail (d h : ι → ℝ) (R : ℝ) :=
  ∑ i ∈ s, max (|d i| - R * h i) 0

theorem tail_nonneg (d h : ι → ℝ) (R : ℝ) : 0 ≤ tail s d h R :=
  sum_nonneg fun _ _ => le_max_right _ _

theorem large_shift (d h : ι → ℝ) (hh : ∀ i ∈ s, 0 ≤ h i)
    {t R : ℝ} (ht : R ≤ |t|) :
    loss s (shift d h t) ≤ 2 * tail s d h R := by
  unfold loss tail
  rw [mul_sum]
  rcases le_abs.mp ht with ht | ht
  · refine le_trans (sub_le_sub_left (le_abs_self _) _) ?_
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro i hi
    unfold shift
    have a := le_max_left (|d i| - R*h i) (0:ℝ)
    have b := le_max_right (|d i| - R*h i) (0:ℝ)
    have c := mul_le_mul_of_nonneg_right ht (hh i hi)
    rcases le_total 0 (d i + t * h i) with u | u
    · rw [abs_of_nonneg u]
      linarith
    · rw [abs_of_nonpos u]
      linarith [neg_le_abs (d i)]
  · refine le_trans (sub_le_sub_left (neg_le_abs _) _) ?_
    rw [sub_neg_eq_add, ← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    unfold shift
    have a := le_max_left (|d i| - R*h i) (0:ℝ)
    have b := le_max_right (|d i| - R*h i) (0:ℝ)
    have c := mul_le_mul_of_nonneg_right ht (hh i hi)
    rcases le_total 0 (d i + t * h i) with u | u
    · rw [abs_of_nonneg u]
      linarith [le_abs_self (d i)]
    · rw [abs_of_nonpos u]
      linarith

/-- Error bound independent of the prior shift t. Only the reference law
needs a bound on its tails. No lower bound on a class mass is required. -/
theorem uniform_comparison (d h e k : ι → ℝ) (t R : ℝ)
    (hh : ∀ i ∈ s, 0 ≤ h i) (hk : ∀ i ∈ s, 0 ≤ k i) (hr : 0 ≤ R) :
    |loss s (shift d h t) - loss s (shift e k t)| ≤
      2 * ((∑ i ∈ s, (|d i - e i| + R * |h i - k i|)) + tail s e k R) := by
  have hpos (i : ι) : 0 ≤ |d i - e i| + R * |h i - k i| :=
    add_nonneg (abs_nonneg _) (mul_nonneg hr (abs_nonneg _))
  rcases le_total |t| R with ht | ht
  · apply (loss_change s _ _).trans
    apply mul_le_mul_of_nonneg_left _ (zero_le_two : (0:ℝ) ≤ 2)
    refine le_add_of_le_of_nonneg (sum_le_sum ?_) (tail_nonneg s e k R)
    intro i _
    rw [show shift d h t i - shift e k t i = (d i-e i) + t*(h i-k i) by
      unfold shift
      ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right ht (abs_nonneg _))
  · have he := large_shift s e k hk ht
    have hd := large_shift s d h hh ht
    have hb : tail s d h R ≤
        (∑ i ∈ s, (|d i - e i| + R * |h i - k i|)) + tail s e k R := by
      unfold tail
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro i _
      apply max_le
      · have a := abs_le.mp (abs_abs_sub_abs_le (d i) (e i))
        have c := mul_le_mul_of_nonneg_left (neg_le_abs (h i-k i)) hr
        linarith [le_max_left (|e i| - R * k i) (0:ℝ)]
      · exact add_nonneg (hpos i) (le_max_right _ _)
    have hp := sum_nonneg (s := s) (fun i _ => hpos i)
    have hn := loss_nonneg s (shift d h t)
    have hm := loss_nonneg s (shift e k t)
    exact abs_le.mpr (by constructor <;> linarith)

/-- Each binary test gives a shift of the signed measure. -/
theorem prior_shift (b p α n : ℝ) :
    n*(b-p) + 2*n*(2*α-1)*((b+p)/2) = 2*n*(α*b-(1-α)*p) := by ring

/-- Conditional sampling from the equal mixture has the same error in
both laws, point by point within a class of masses u and v. -/
theorem mixture_errors (b p u v : ℝ) (huv : 0 < u+v) :
    b-u*((b+p)/(u+v)) = (b*v-p*u)/(u+v) ∧
    p-v*((b+p)/(u+v)) = -(b*v-p*u)/(u+v) := by
  have h := ne_of_gt huv
  constructor <;> field_simp <;> ring

/-- Lower certificate for any class-preserving simulation with output
weight k. This includes classes of zero mass under either state. -/
theorem simulation_lower (b p u v k : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |b*v-p*u| ≤ max u v * (|b-u*k| + |p-v*k|) := by
  rw [show b*v-p*u = v*(b-u*k) - u*(p-v*k) by ring, mul_add]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))

theorem paired_offset (θ b c g j k m : ℝ) :
    let a := fun i : ℝ => θ*b*(i-m) + c/2*(b^2*((i-m)^2-m)+g*(i-m))
    a k - a j = (k-j)*(θ*b+c/2*g+c/2*b^2*(k+j-2*m)) := by
  dsimp
  ring

/-- Weighted conditional errors cannot beat sampling the more heavily
weighted law. The two endpoint choices attain the two candidate values. -/
theorem weighted_class (b p k : ι → ℝ) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    min u v * (∑ i ∈ s, |b i-p i|) ≤
      u * (∑ i ∈ s, |b i-k i|) + v * (∑ i ∈ s, |p i-k i|) := by
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have h : |b i-p i| ≤ |b i-k i| + |p i-k i| := by
    rw [show b i-p i = (b i-k i)-(p i-k i) by ring]
    exact abs_sub _ _
  apply (mul_le_mul_of_nonneg_left h (le_min hu hv)).trans
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _))

/-- In the reward envelope decomposition the sum of the prior weights
of all the binary tests is at most one. -/
theorem hinge_budget (d e : ι → ℝ) (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hd : ∑ i ∈ s, d i ≤ 1) (he : ∑ i ∈ s, e i ≤ 1) :
    (∑ i ∈ s, (a*d i + (1-a)*e i)) ≤ 1 := by
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have h := mul_le_mul_of_nonneg_left hd ha
  have k := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr ha')
  linarith

end Reconstruction
