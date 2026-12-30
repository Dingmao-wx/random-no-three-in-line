import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Weighted couplings of finite report spaces and the joint-output comparison. -/
noncomputable section
namespace JointOutputs
open Finset

variable {α β γ R : Type*}

def average (I : Finset α) (w f a d : α → ℝ) :=
  ∑ i ∈ I, w i * f i * (1 - a i) * (1 - d i)

def discrepancy (I : Finset α) (J : Finset β) (p : α → β → ℝ)
    (a : α → ℝ) (b : β → ℝ) :=
  ∑ i ∈ I, ∑ j ∈ J, p i j * |a i - b j|

/-- Structure of an unchanged subcoupling. Its rows are the masses of safe
forward moves, its columns the masses of safe reverse moves. -/
structure Moves (I : Finset α) (J : Finset β) (p u : α → β → ℝ)
    (w a f : α → ℝ) (v d g : β → ℝ) : Prop where
  nonneg : ∀ i ∈ I, ∀ j ∈ J, 0 ≤ u i j
  dominated : ∀ i ∈ I, ∀ j ∈ J, u i j ≤ p i j
  same : ∀ i ∈ I, ∀ j ∈ J, u i j * f i = u i j * g j
  row : ∀ i ∈ I, ∑ j ∈ J, u i j = w i * (1-a i)
  col : ∀ j ∈ J, ∑ i ∈ I, u i j = v j * (1-d j)

/-- Construct a subcoupling from reports by keeping exactly the matching entries. -/
theorem from_reports [DecidableEq R]
    (I : Finset α) (J : Finset β) (p : α → β → ℝ) (x : α → R) (y : β → R)
    (F : R → ℝ) (w a : α → ℝ) (v d : β → ℝ)
    (hp : ∀ i ∈ I, ∀ j ∈ J, 0 ≤ p i j)
    (hr : ∀ i ∈ I, ∑ j ∈ J, (if x i = y j then p i j else 0) = w i * (1-a i))
    (hc : ∀ j ∈ J, ∑ i ∈ I, (if x i = y j then p i j else 0) = v j * (1-d j)) :
    Moves I J p (fun i j => if x i = y j then p i j else 0) w a (F ∘ x) v d (F ∘ y) := by
  refine ⟨?_, ?_, ?_, hr, hc⟩
  · intro i hi j hj
    split
    · exact hp i hi j hj
    · exact le_rfl
  · intro i hi j hj
    split
    · exact le_rfl
    · exact hp i hi j hj
  · intro i hi j hj
    by_cases h : x i = y j <;> simp [h]

theorem move_comparison {I : Finset α} {J : Finset β} {p u : α → β → ℝ}
    {w a f : α → ℝ} {v d g : β → ℝ} (b : β → ℝ)
    (h : Moves I J p u w a f v d g)
    (hf : ∀ i ∈ I, 0 ≤ f i ∧ f i ≤ 1) :
    average I w f a a ≤ average J v g b d + discrepancy I J p a b := by
  have left : average I w f a a =
      ∑ i ∈ I, ∑ j ∈ J, u i j * f i * (1-a i) := by
    apply sum_congr rfl
    intro i hi
    rw [← sum_mul, ← sum_mul, h.row i hi]
    ring
  have right : average J v g b d =
      ∑ i ∈ I, ∑ j ∈ J, u i j * g j * (1-b j) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    rw [← sum_mul, ← sum_mul, h.col j hj]
    ring
  rw [left, right, discrepancy, ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j hj
  rw [← h.same i hi j hj]
  have h0 : 0 ≤ u i j * f i := mul_nonneg (h.nonneg i hi j hj) (hf i hi).1
  have h1 : u i j * f i ≤ p i j := by
    exact (mul_le_of_le_one_right (h.nonneg i hi j hj) (hf i hi).2).trans
      (h.dominated i hi j hj)
  linarith [mul_le_mul_of_nonneg_left (neg_le_abs (a i - b j)) h0,
    mul_le_mul_of_nonneg_right h1 (abs_nonneg (a i - b j))]

theorem square_identity (I : Finset α) (w f a d : α → ℝ) :
    average I w f a a + average I w f d d =
      2 * average I w f a d + ∑ i ∈ I, w i * f i * (a i - d i)^2 := by
  unfold average
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intros
  ring

/-- The two adjacent couplings imply (2.3), with no exceptional set. -/
theorem product_curvature {I : Finset α} {J : Finset β} {K : Finset γ}
    {p u : α → β → ℝ} {q t : α → γ → ℝ}
    {w a f d : α → ℝ} {v e g : β → ℝ} {z c l : γ → ℝ}
    (b : β → ℝ) (r : γ → ℝ)
    (h : Moves I J p u w a f v e g) (k : Moves I K q t w d f z c l)
    (hf : ∀ i ∈ I, 0 ≤ f i ∧ f i ≤ 1) :
    2 * average I w f a d - average K z l c r - average J v g b e ≤
      discrepancy I K q d r + discrepancy I J p a b -
        ∑ i ∈ I, w i * f i * (a i - d i)^2 := by
  have hl : average K z l c r = average K z l r c := by
    apply sum_congr rfl
    intros
    ring
  rw [hl]
  linarith [square_identity I w f a d, move_comparison b h hf, move_comparison r k hf]

/-- On a deletion square a changed status forces an integer mixed
difference of absolute value at least one for some coordinate. -/
theorem square_witness (x y z t : α → ℤ)
    (h : (x ≠ y ∧ z = t) ∨ (x = y ∧ z ≠ t)) :
    ∃ i, 1 ≤ (x i - y i - z i + t i)^2 := by
  have h0 : ∃ i, x i - y i - z i + t i ≠ 0 := by
    by_contra! hc
    rcases h with ⟨h₁, rfl⟩ | ⟨rfl, h₂⟩
    · apply h₁
      funext i
      linarith [hc i]
    · apply h₂
      funext i
      linarith [hc i]
  obtain ⟨i, hi⟩ := h0
  exact ⟨i, Int.add_one_le_of_lt (sq_pos_of_ne_zero hi)⟩

/-- Atom of the bias correction after taking two discrete derivatives. -/
theorem spectral_weight (p k : ℝ) (hp : p ≤ 1/2) (hk : 1 ≤ k) :
    k/(1-p) + k*(k-1)/(1-p)^2 ≤ 4*k^2 := by
  have h : 0 < 1-p := by linarith
  have h₁ : k/(1-p) ≤ 2*k := by
    rw [div_le_iff₀ h]
    nlinarith
  have h₂ : k*(k-1)/(1-p)^2 ≤ 4*(k*(k-1)) := by
    rw [div_le_iff₀ (by positivity : 0 < (1-p)^2)]
    have ha : 1 ≤ 4*(1-p)^2 := by nlinarith
    have hb : 0 ≤ k*(k-1) := by nlinarith
    linarith [mul_le_mul_of_nonneg_left ha hb]
  linarith

theorem spectral_sum (I : Finset α) (p : ℝ) (k c : α → ℝ)
    (hp : p ≤ 1/2) (hk : ∀ i ∈ I, k i = 0 ∨ 1 ≤ k i) :
    ∑ i ∈ I, (k i/(1-p) + k i*(k i-1)/(1-p)^2)*c i^2 ≤
      4 * ∑ i ∈ I, k i^2 * c i^2 := by
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [← mul_assoc]
  rcases hk i hi with h|h
  · simp [h]
  · exact mul_le_mul_of_nonneg_right (spectral_weight p _ hp h) (sq_nonneg _)

/-- Parseval in a finite weighted orthonormal system. -/
theorem parseval [DecidableEq β] (I : Finset α) (J : Finset β) (w : α → ℝ)
    (χ : β → α → ℝ) (c : β → ℝ)
    (h : ∀ j ∈ J, ∀ k ∈ J, ∑ i ∈ I, w i * χ j i * χ k i = if j = k then 1 else 0) :
    ∑ i ∈ I, w i * (∑ j ∈ J, c j * χ j i)^2 = ∑ j ∈ J, c j^2 := by
  have he : ∀ i ∈ I, w i * (∑ j ∈ J, c j * χ j i)^2 =
      ∑ j ∈ J, ∑ k ∈ J, c j*c k * (w i * χ j i * χ k i) := by
    intro i _
    rw [sq, sum_mul, mul_sum]
    apply sum_congr rfl
    intro j _
    rw [mul_sum, mul_sum]
    apply sum_congr rfl
    intros
    ring
  rw [sum_congr rfl he, sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [sum_comm]
  have e : ∀ k ∈ J, ∑ i ∈ I, c j*c k * (w i * χ j i * χ k i) =
      if j = k then c j^2 else 0 := by
    intro k hk
    rw [← mul_sum, h j hj k hk]
    by_cases heq : j = k
    · simp [heq, sq]
    · simp [heq]
  rw [sum_congr rfl e]
  simp [hj]

/-- The resampling differences of a Boolean function all have the same sign. -/
theorem common_sign (J : Finset γ) (f : ℝ) (e : γ → ℝ) (hf : f = 0 ∨ f = 1)
    (he : ∀ j ∈ J, 0 ≤ e j ∧ e j ≤ 1) :
    (∑ j ∈ J, |f - e j|)^2 = (∑ j ∈ J, (f - e j))^2 := by
  rcases hf with rfl|rfl
  · have h : ∀ j ∈ J, |(0:ℝ) - e j| = -(0 - e j) :=
      fun j hj => abs_of_nonpos (by linarith [(he j hj).1])
    rw [sum_congr rfl h, sum_neg_distrib, neg_sq]
  · have h : ∀ j ∈ J, |(1:ℝ) - e j| = 1 - e j :=
      fun j hj => abs_of_nonneg (by linarith [(he j hj).2])
    rw [sum_congr rfl h]

/-- The local resampling formula (3.1) from orthogonality and the
diagonal action of the resampling generator on the given expansion. -/
theorem local_formula [DecidableEq β] (I : Finset α) (J : Finset β) (K : Finset γ)
    (w f : α → ℝ) (e : α → γ → ℝ) (χ : β → α → ℝ) (c k : β → ℝ)
    (hf : ∀ i ∈ I, f i = 0 ∨ f i = 1) (he : ∀ i ∈ I, ∀ j ∈ K, 0 ≤ e i j ∧ e i j ≤ 1)
    (ho : ∀ j ∈ J, ∀ l ∈ J, ∑ i ∈ I, w i * χ j i * χ l i = if j = l then 1 else 0)
    (hd : ∀ i ∈ I, ∑ j ∈ K, (f i - e i j) = ∑ j ∈ J, (k j*c j) * χ j i) :
    ∑ i ∈ I, w i * (∑ j ∈ K, |f i - e i j|)^2 = ∑ j ∈ J, k j^2 * c j^2 := by
  have h := parseval I J w χ (fun j => k j*c j) ho
  simp only [mul_pow] at h
  rw [← h]
  apply sum_congr rfl
  intro i hi
  rw [common_sign K _ _ (hf i hi) (he i hi), hd i hi]

open Real

/-- For each satisfying word, average the log gain over orders. -/
theorem mean_exp (J : Finset β) (v l : β → ℝ) (s : ℝ)
    (hv : ∀ j ∈ J, 0 ≤ v j) (hm : ∑ j ∈ J, v j = 1)
    (hl : s ≤ ∑ j ∈ J, v j * l j) :
    exp s ≤ ∑ j ∈ J, v j * exp (l j) := by
  have h : ∀ j ∈ J, v j * (l j + (1-s)) * exp s ≤ v j * exp (l j) := by
    intro j hj
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (hv j hj)
    have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (l j-s)) (exp_pos s).le
    rw [← exp_add, sub_add_cancel] at hh
    linarith
  have ht := sum_le_sum h
  simp only [← sum_mul, mul_add, sum_add_distrib, hm, one_mul] at ht
  linarith [mul_le_mul_of_nonneg_right hl (exp_pos s).le]

/-- The exponential moment of scaled sensitivity from the average gain
and the probability budget for each order. -/
theorem forced_moment (I : Finset α) (J : Finset β) (p s : α → ℝ)
    (v : β → ℝ) (l : α → β → ℝ)
    (hp : ∀ i ∈ I, 0 ≤ p i) (hv : ∀ j ∈ J, 0 ≤ v j)
    (hm : ∑ j ∈ J, v j = 1)
    (hgain : ∀ i ∈ I, s i ≤ ∑ j ∈ J, v j * l i j)
    (hcost : ∀ j ∈ J, ∑ i ∈ I, p i * exp (l i j) ≤ 1) :
    ∑ i ∈ I, p i * exp (s i) ≤ 1 := by
  have h := sum_le_sum (s := I) (fun i hi =>
    mul_le_mul_of_nonneg_left (mean_exp J v (l i) (s i) hv hm (hgain i hi)) (hp i hi))
  apply h.trans
  simp only [mul_sum]
  rw [sum_comm]
  refine le_trans ?_ hm.le
  apply sum_le_sum
  intro j hj
  simp only [mul_left_comm (p _) (v j), ← mul_sum]
  exact mul_le_of_le_one_right (hv j hj) (hcost j hj)

theorem quadratic_exp (x : ℝ) (h : 0 ≤ x) : x^2 ≤ exp x := by
  have h₁ : x ≤ exp (x/2) := by
    have ht : x ≤ (x/4+1)^2 := by nlinarith [sq_nonneg (x/4-1)]
    apply ht.trans
    have ha := pow_le_pow_left₀ (by linarith : 0 ≤ x/4+1) (add_one_le_exp (x/4)) 2
    rw [sq (exp _), ← exp_add, show x/4+x/4 = x/2 by ring] at ha
    exact ha
  have he := pow_le_pow_left₀ h h₁ 2
  rwa [sq (exp _), ← exp_add, add_halves] at he

/-- A pointwise bound for the sum of the first two moments on the good side. -/
theorem moment_atom (t b : ℝ) (ht : 0 ≤ t) (hb : 0 ≤ b) :
    t^2 + t ≤ b^2+b + (2*b+2)*exp (t-b) := by
  rcases le_total t b with h|h
  · have hh : 0 ≤ (2*b+2)*exp (t-b) := by positivity
    linarith [pow_le_pow_left₀ ht h 2]
  · have hh := mul_le_mul_of_nonneg_left (add_one_le_exp (t-b))
      (by linarith : 0 ≤ 2*b+1)
    linarith [quadratic_exp (t-b) (by linarith)]

/-- t is sensitivity divided by width. Outside I, the second moment is
bounded by the first, transferred by reversibility and denoted by bad. -/
theorem coding_energy (I : Finset α) (p t : α → ℝ) (b bad : ℝ)
    (hp : ∀ i ∈ I, 0 ≤ p i) (ht : ∀ i ∈ I, 0 ≤ t i) (hb : 0 ≤ b)
    (hm : ∑ i ∈ I, p i = exp (-b))
    (he : ∑ i ∈ I, p i * exp (t i) ≤ 1)
    (hr : bad ≤ ∑ i ∈ I, p i * t i) :
    (∑ i ∈ I, p i * (t i)^2) + bad ≤ 3*exp (-b)*(1+b)^2 := by
  have h := sum_le_sum (s := I) (fun i hi =>
    mul_le_mul_of_nonneg_left (moment_atom _ _ (ht i hi) hb) (hp i hi))
  simp only [mul_add (p _), sum_add_distrib, exp_sub, div_eq_mul_inv,
    ← exp_neg, mul_left_comm (p _) (2*b+2), ← mul_assoc (p _) (exp _), ← sum_mul,
    ← mul_sum, hm] at h
  have h₁ := mul_le_mul_of_nonneg_right he (exp_pos (-b)).le
  have h₂ := mul_le_mul_of_nonneg_left h₁ (by linarith : 0 ≤ 2*b+2)
  linarith [show 0 ≤ (2*b^2+3*b+1)*exp (-b) by positivity]

end JointOutputs
