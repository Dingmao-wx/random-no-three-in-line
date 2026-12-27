import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Section 16. All site indices run over the observation.
The coordinate y is the indicator of membership in the noise set.
We clear the common normalization m*k throughout. -/

namespace EntropyExchange
open Finset Real
noncomputable section

/-- The argument is the absence probability q. This is g(1-q) in the paper. -/
def G (q : ℝ) := 1-q+q*log q

def D (z a b : ℝ) := z*log (z/(a*b))-z+a*b

theorem symmD (z a b : ℝ) : D z a b = D z b a := by
  unfold D
  rw [mul_comm a b]

theorem nonnegD (z a b : ℝ) (hz : 0 ≤ z) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : a*b = 0 → z = 0) : 0 ≤ D z a b := by
  by_cases h : z = 0
  · simp [D,h,mul_nonneg ha hb]
  have hp := lt_of_le_of_ne hz (Ne.symm h)
  have hab := lt_of_le_of_ne (mul_nonneg ha hb) (Ne.symm (mt hs h))
  have t := log_le_sub_one_of_pos (div_pos hab hp)
  rw [← inv_div, log_inv, inv_div] at t
  have e := mul_le_mul_of_nonneg_left t hz
  rw [mul_sub, mul_div_cancel₀ _ h] at e
  unfold D
  linarith only [e]

theorem boundsG (q : ℝ) (hq : 0 ≤ q) : 0 ≤ G q ∧ G q ≤ (1-q)^2 := by
  constructor
  · have t := nonnegD q 1 1 hq (by norm_num) (by norm_num) (by simp)
    simp only [D,one_mul,div_one] at t
    unfold G
    linarith
  · by_cases h : q = 0
    · simp [G,h]
    have t := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
      (lt_of_le_of_ne hq (Ne.symm h))) hq
    unfold G
    linarith only [t]

/-- Conditional entropy increment at a single output coordinate. -/
theorem output_term (z a b : ℝ) (hs : a*b = 0 → z = 0) :
    b * (G (z/b) - G a) = D z a b + (z-a*b)*log a := by
  by_cases h : z = 0
  · simp [G,D,h]
    ring
  have hab := mt hs h
  have hb := right_ne_zero_of_mul hab
  have ha := left_ne_zero_of_mul hab
  unfold G D
  rw [log_div h hb, log_div h hab, log_mul ha hb]
  field_simp
  ring

/-- The expected difference of the log scores conditional on a deletion,
multiplied by the joint mass. A zero joint mass contributes zero. -/
theorem input_term (z a b : ℝ) (hs : a*b = 0 → z = 0) :
    z*(log (z/a) - log b) = D z a b + (z-a*b) := by
  by_cases h : z = 0
  · simp [h,D]
  have hab := mt hs h
  have hb := right_ne_zero_of_mul hab
  have ha := left_ne_zero_of_mul hab
  unfold D
  rw [log_div h ha, log_div h hab, log_mul ha hb]
  ring

variable {ι Ω : Type*} [Fintype ι] [Fintype Ω]

theorem output_sum (q f : ι → ℝ) (z : ι → ι → ℝ)
    (hs : ∀ i j, q i*q j = 0 → z i j = 0)
    (ht : ∀ i j, z i j = z j i)
    (hrow : ∀ i, ∑ j, (z i j - q i*q j) = 0) :
    (∑ j, q j * (∑ i, f i * (G (z j i / q j) - G (q i)))) =
    ∑ i, f i * ∑ j, D (z i j) (q i) (q j) := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have b : (∑ j, q j * (f i * (G (z j i / q j) - G (q i)))) =
      ∑ j, (f i * D (z i j) (q i) (q j) +
        f i * log (q i) * (z i j - q i*q j)) := by
    refine sum_congr rfl fun j _ => ?_
    rw [ht j i, mul_left_comm, output_term _ _ _ (hs i j)]
    ring
  rw [b, sum_add_distrib, ← mul_sum, ← mul_sum, hrow i, mul_zero, add_zero]

theorem input_sum (q f : ι → ℝ) (z : ι → ι → ℝ)
    (hs : ∀ i j, q i*q j = 0 → z i j = 0)
    (hrow : ∀ i, ∑ j, (z i j - q i*q j) = 0) :
    (∑ i, f i * ∑ j, z i j * (log (z i j / q i) - log (q j))) =
    ∑ i, f i * ∑ j, D (z i j) (q i) (q j) := by
  refine sum_congr rfl fun i _ => ?_
  have t := fun j => input_term _ _ _ (hs i j)
  simp only [t, sum_add_distrib, hrow i, add_zero]

def marg (p : Ω → ℝ) (y : Ω → ι → ℝ) (i : ι) := ∑ w, p w * y w i

def joint (p : Ω → ℝ) (y : Ω → ι → ℝ) (i j : ι) :=
  ∑ w, p w * y w i * y w j

omit [Fintype ι] in
theorem joint_symm (p : Ω → ℝ) (y : Ω → ι → ℝ) (i j : ι) :
    joint p y i j = joint p y j i := by
  unfold joint
  exact sum_congr rfl fun w _ => by ring

omit [Fintype ι] in
theorem support (p : Ω → ℝ) (y : Ω → ι → ℝ)
    (hn : ∀ w, 0 ≤ p w) (hy : ∀ w i, 0 ≤ y w i) (i j : ι)
    (h : marg p y i * marg p y j = 0) : joint p y i j = 0 := by
  have z (a b : ι) (ha : marg p y a = 0) : joint p y a b = 0 := by
    have t := (sum_eq_zero_iff_of_nonneg
      (fun w _ => mul_nonneg (hn w) (hy w a))).mp ha
    exact sum_eq_zero fun w hw => by rw [t w hw, zero_mul]
  rcases mul_eq_zero.mp h with h|h
  · exact z i j h
  · rw [joint_symm]
    exact z j i h

theorem total (p : Ω → ℝ) (y : Ω → ι → ℝ) (m : ℝ)
    (hp : ∑ w, p w = 1) (hm : ∀ w, ∑ i, y w i = m) :
    ∑ i, marg p y i = m := by
  unfold marg
  rw [sum_comm]
  simp only [← mul_sum, hm, ← sum_mul, hp, one_mul]

theorem balanced (p : Ω → ℝ) (y : Ω → ι → ℝ) (m : ℝ)
    (hp : ∑ w, p w = 1) (hm : ∀ w, ∑ i, y w i = m) (i : ι) :
    ∑ j, (joint p y i j - marg p y i * marg p y j) = 0 := by
  rw [sum_sub_distrib, ← mul_sum, total p y m hp hm]
  unfold joint marg
  rw [sum_comm]
  simp only [← mul_sum, hm, ← sum_mul, sub_self]

/-- k times V, with a zero summand at each forced plant site. -/
def score (k : ℝ) (q y : ι → ℝ) := k + ∑ j, y j * log (q j)

theorem score_mean (p : Ω → ℝ) (y : Ω → ι → ℝ) (m k : ℝ)
    (hp : ∑ w, p w = 1) (hm : ∀ w, ∑ i, y w i = m)
    (hcard : (Fintype.card ι : ℝ) = m+k) :
    (∑ w, p w * score k (marg p y) (y w)) = ∑ j, G (marg p y j) := by
  unfold score G
  simp only [mul_add, sum_add_distrib, ← sum_mul, hp, one_mul,
    sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hcard, mul_one, total p y m hp hm]
  simp only [mul_sum]
  rw [sum_comm]
  simp only [← mul_assoc, ← sum_mul]
  unfold marg
  ring

/-- The score difference, averaged over the actual possible noise sets.
The old absent coordinates have values y w j. The deleted site has
updated absence probability one on its support, hence log one = 0. -/
theorem score_row (p : Ω → ℝ) (y : Ω → ι → ℝ) (k : ℝ) (i : ι) :
    (∑ w, p w * y w i *
      (score k (fun j => joint p y i j / marg p y i) (y w) -
       score k (marg p y) (y w))) =
    ∑ j, joint p y i j * (log (joint p y i j / marg p y i) - log (marg p y j)) := by
  unfold score
  simp only [add_sub_add_left_eq_sub, ← sum_sub_distrib, ← mul_sub]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  unfold joint
  rw [sum_mul]
  exact sum_congr rfl fun w _ => by ring

omit [Fintype ι] in
theorem deleted_coordinate (p : Ω → ℝ) (y : Ω → ι → ℝ) (i : ι)
    (hy : ∀ w, y w i = 0 ∨ y w i = 1) (hi : marg p y i ≠ 0) :
    joint p y i i / marg p y i = 1 := by
  have h : joint p y i i = marg p y i := by
    refine sum_congr rfl fun w _ => ?_
    rcases hy w with h|h <;> simp [h]
  rw [h, div_self hi]

/-- All three expressions in (16.2), conditional on a given observation
and multiplied by m*k. The site weights may have either sign. The proof
works even for nonnegative fractional noise vectors with constant total.
For indicator vectors, deleted_coordinate justifies retaining all coordinates. -/
theorem conditional_exchange (p : Ω → ℝ) (y : Ω → ι → ℝ) (m k : ℝ) (f : ι → ℝ)
    (hp : ∑ w, p w = 1) (hn : ∀ w, 0 ≤ p w) (hy : ∀ w i, 0 ≤ y w i)
    (hm : ∀ w, ∑ i, y w i = m) :
    let q := marg p y
    let z := joint p y
    let left := ∑ j, q j * ∑ i, f i * (G (z j i / q j) - G (q i))
    let middle := ∑ i, f i * ∑ w, p w * y w i *
      (score k (fun j => z i j / q i) (y w) - score k q (y w))
    let right := ∑ i, f i * ∑ j, D (z i j) (q i) (q j)
    left = middle ∧ middle = right := by
  dsimp only
  have hs := support p y hn hy
  have hr := balanced p y m hp hm
  have a := output_sum (marg p y) f (joint p y) hs (joint_symm p y) hr
  have b := input_sum (marg p y) f (joint p y) hs hr
  simp only [score_row]
  exact ⟨a.trans b.symm, b⟩

theorem nonneg_step (p : Ω → ℝ) (y : Ω → ι → ℝ) (m : ℝ) (f : ι → ℝ)
    (hp : ∑ w, p w = 1) (hn : ∀ w, 0 ≤ p w) (hy : ∀ w i, 0 ≤ y w i)
    (hm : ∀ w, ∑ i, y w i = m) (hf : ∀ i, 0 ≤ f i) :
    0 ≤ ∑ j, marg p y j * ∑ i, f i *
      (G (joint p y j i / marg p y j) - G (marg p y i)) := by
  rw [output_sum _ _ _ (support p y hn hy) (joint_symm p y) (balanced p y m hp hm)]
  have hq (i : ι) : 0 ≤ marg p y i :=
    sum_nonneg fun w _ => mul_nonneg (hn w) (hy w i)
  refine sum_nonneg fun i _ => mul_nonneg (hf i) (sum_nonneg fun j _ => ?_)
  exact nonnegD _ _ _ (sum_nonneg fun w _ =>
    mul_nonneg (mul_nonneg (hn w) (hy w i)) (hy w j)) (hq i) (hq j) (support p y hn hy i j)

/-- The pointwise nonnegative error in the Gaussian comparison (16.7).
The threshold rule at equality uses the lower closed half-line. -/
theorem threshold_slack (x z h : ℝ) (hh : 0 ≤ h) (hh' : h ≤ 1) :
    let b : ℝ := if x ≤ z then 1 else 0
    (h-b)*(x-z) = |x-z| * |h-b| := by
  dsimp only
  split
  next hx =>
    rw [abs_of_nonpos (sub_nonpos.mpr hx), abs_of_nonpos (sub_nonpos.mpr hh')]
    ring
  next hx =>
    rw [sub_zero, abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hx)), abs_of_nonneg hh]
    ring

end
end EntropyExchange
