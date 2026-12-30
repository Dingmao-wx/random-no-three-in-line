import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite comparisons in Section 7. We allow arbitrary finite weights. -/
noncomputable section
namespace SliceCurvature
open Finset

def cap (x : ℝ) := 1 / max (1-x) (1/2)

theorem cap_nonneg (x : ℝ) : 0 ≤ cap x := by
  unfold cap
  exact div_nonneg zero_le_one (le_trans (by norm_num : (0:ℝ) ≤ 1/2) (le_max_right _ _))

theorem cap_control (x : ℝ) : (1-x)*cap x ≤ 1 := by
  have h : (0:ℝ) < max (1-x) (1/2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  unfold cap
  rw [← mul_div_assoc, mul_one]
  exact (div_le_one h).2 (le_max_left _ _)

theorem cap_lipschitz (x y : ℝ) : cap x - cap y ≤ 4 * |x-y| := by
  let a := max (1-x) (1/2)
  let b := max (1-y) (1/2)
  have ha : 1/2 ≤ a := le_max_right _ _
  have hb : 1/2 ≤ b := le_max_right _ _
  have h : b ≤ a + |x-y| := by
    apply max_le
    · have hx : 1-x ≤ a := le_max_left _ _
      linarith [le_abs_self (x-y)]
    · linarith [abs_nonneg (x-y)]
  have hab : 1 ≤ 4*(a*b) := by nlinarith
  change 1/a - 1/b ≤ _
  rw [div_sub_div _ _ (by linarith : a ≠ 0) (by linarith : b ≠ 0)]
  apply (div_le_iff₀ (mul_pos (by linarith : 0 < a) (by linarith : 0 < b))).2
  linarith [mul_le_mul_of_nonneg_right hab (abs_nonneg (x-y))]

theorem reciprocal_square (a d : ℝ) (ha : a ≤ 1/2) (hd : d ≤ 1/2) :
    (1-a)*cap d + (1-d)*cap a - 2 = (a-d)^2 / ((1-a)*(1-d)) := by
  unfold cap
  rw [max_eq_left (by linarith : 1/2 ≤ 1-d), max_eq_left (by linarith : 1/2 ≤ 1-a)]
  have h : 0 < 1-a := by linarith
  have k : 0 < 1-d := by linarith
  field_simp
  ring

def exceptional (a d : ℝ) : ℝ := if max a d ≤ 1/2 then 0 else 1

theorem local_cost (a d f : ℝ) (ha : a ≤ 1) (hd : d ≤ 1) (hf : 0 ≤ f) (hf' : f ≤ 1) :
    2*f ≤ f*((1-a)*cap d) + f*((1-d)*cap a) + 2*exceptional a d := by
  unfold exceptional
  split
  · rename_i h
    obtain ⟨ha', hd'⟩ := max_le_iff.mp h
    have h₀ : 0 ≤ (1-a)*cap d + (1-d)*cap a - 2 := by
      rw [reciprocal_square a d ha' hd']
      exact div_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hd))
    linarith [mul_nonneg hf h₀]
  · linarith [mul_nonneg hf (mul_nonneg (sub_nonneg.mpr ha) (cap_nonneg d)),
      mul_nonneg hf (mul_nonneg (sub_nonneg.mpr hd) (cap_nonneg a))]

variable {ι : Type*}

/-- Change the endpoint of a weight along unchanged edges.
The weight w includes the event and the unchanged-edge indicator. -/
theorem switch_endpoint (I : Finset ι) (w x y : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) :
    ∑ i ∈ I, w i * cap (x i) ≤
      (∑ i ∈ I, w i * cap (y i)) + 4 * ∑ i ∈ I, w i * |x i-y i| := by
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  linarith [mul_le_mul_of_nonneg_left (cap_lipschitz (x i) (y i)) (hw i hi)]

/-- (7.4) given the two bounds from transporting the unchanged moves. -/
theorem curvature (I : Finset ι) (w a d f : ι → ℝ) (plus minus gD gA : ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (ha : ∀ i ∈ I, a i ≤ 1) (hd : ∀ i ∈ I, d i ≤ 1)
    (hf : ∀ i ∈ I, 0 ≤ f i) (hf' : ∀ i ∈ I, f i ≤ 1)
    (hp : ∑ i ∈ I, w i * (f i*((1-a i)*cap (d i))) ≤ plus + 4*gD)
    (hm : ∑ i ∈ I, w i * (f i*((1-d i)*cap (a i))) ≤ minus + 4*gA) :
    2 * (∑ i ∈ I, w i * f i) - plus - minus ≤
      4*gD + 4*gA + 2 * ∑ i ∈ I, w i * exceptional (a i) (d i) := by
  have h := sum_le_sum (s := I) (fun i hi =>
    mul_le_mul_of_nonneg_left (local_cost _ _ _ (ha i hi) (hd i hi) (hf i hi) (hf' i hi)) (hw i hi))
  simp only [mul_add, mul_left_comm (w _) (2:ℝ), sum_add_distrib, ← mul_sum] at h
  linarith

def bend (q : ℕ → ℝ) (i : ℕ) := 2*q (i+1) - q i - q (i+2)

/-- Summation by parts, retaining the two boundary terms. -/
theorem exchange (n : ℕ) (q u : ℕ → ℝ) :
    ∑ i ∈ range n, u (i+1) * bend q i =
      (∑ i ∈ range n, q (i+1) * bend u i) +
       u 0*q 1 - u 1*q 0 + u (n+1)*q n - u n*q (n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, ih]
    unfold bend
    ring

/-- An adjacent-weight recursion determines the kernel action on every test.
The interior source p can be a point mass at the prescribed size. -/
theorem kernel_identity (n : ℕ) (q u p w : ℕ → ℝ)
    (h0 : u 0 = 0) (hn : u (n+1) = 0)
    (hl : u 1 = w 0) (hr : u n = w (n+1))
    (he : ∀ i ∈ range n, bend u i = p (i+1) - w (i+1)) :
    (∑ i ∈ range n, p (i+1)*q (i+1)) -
      (w 0*q 0 + (∑ i ∈ range n, w (i+1)*q (i+1)) + w (n+1)*q (n+1)) =
      ∑ i ∈ range n, u (i+1)*bend q i := by
  have h : ∑ i ∈ range n, q (i+1)*bend u i =
      (∑ i ∈ range n, p (i+1)*q (i+1)) - ∑ i ∈ range n, w (i+1)*q (i+1) := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    rw [he i hi]
    ring
  rw [exchange, h, h0, hn, hl, hr]
  ring

/-- The binomial upper-tail cancellation given the consecutive mass ratios.
Here w has support from 0 to n and m=p*n. -/
theorem upper_tail (n : ℕ) (m p : ℝ) (w : ℕ → ℝ)
    (hmean : p*n = m)
    (hw : ∀ i < n, p*((n:ℝ)-i)*w i = (1-p)*((i:ℝ)+1)*w (i+1))
    (j : ℕ) (hj : j ≤ n) :
    ∑ i ∈ Ico j n, (((i:ℝ)+1)-m)*w (i+1) = p*((n:ℝ)-j)*w j := by
  let f (i : ℕ) := p*((n:ℝ)-i)*w i
  calc
    _ = ∑ i ∈ Ico j n, (f i - f (i+1)) := by
      apply sum_congr rfl
      intro i hi
      dsimp [f]
      rw [hw i (mem_Ico.mp hi).2]
      push_cast
      rw [← hmean]
      ring
    _ = f j - f n := by
      rw [← neg_sub (f n) (f j), ← sum_Ico_sub f hj, ← sum_neg_distrib]
      simp only [neg_sub]
    _ = _ := by simp [f]

def hinge (k j : ℕ) : ℝ := max ((k:ℝ)-j) 0

theorem hinge_bend (k i : ℕ) :
    bend (hinge k) i = if k = i+1 then -1 else 0 := by
  unfold bend hinge
  push_cast
  split
  · rename_i h
    rw [h]
    push_cast
    simp only [sub_self, max_self]
    rw [max_eq_left (by linarith : 0 ≤ (i:ℝ)+1-i),
      max_eq_right (by linarith : (i:ℝ)+1-(i+2) ≤ 0)]
    ring
  · rename_i h
    rcases lt_or_gt_of_ne h with h|h
    · have h₁ : (k:ℝ) ≤ i := by exact_mod_cast Nat.le_of_lt_succ h
      repeat rw [max_eq_right (by linarith)]
      ring
    · have h₁ : (i:ℝ)+2 ≤ k := by exact_mod_cast Nat.succ_le_of_lt h
      repeat rw [max_eq_left (by linarith)]
      ring

/-- Express an arbitrary test on a finite interval in the hinge basis. -/
theorem reconstruct (n k : ℕ) (q : ℕ → ℝ) (hk : k ≤ n) :
    ∑ i ∈ range n, hinge k (i+1) * bend q i =
      q 0 + (k:ℝ)*(q 1 - q 0) - q k := by
  rw [exchange]
  have h : hinge k n = 0 := max_eq_right (sub_nonpos.mpr (by exact_mod_cast hk))
  have h' : hinge k (n+1) = 0 :=
    max_eq_right (sub_nonpos.mpr (by exact_mod_cast Nat.le_succ_of_le hk))
  rw [h, h']
  cases k with
  | zero =>
    simp [hinge_bend, hinge]
  | succ k =>
    have h₀ : hinge (k+1) 0 = (k:ℝ)+1 := by simp [hinge]; positivity
    have h₁ : hinge (k+1) 1 = (k:ℝ) := by simp [hinge]
    rw [h₀,h₁]
    have h₂ : k ∈ range n := mem_range.mpr hk
    simp only [hinge_bend, Nat.succ.injEq, mul_ite, mul_zero, sum_ite_eq, if_pos h₂]
    push_cast
    ring

def kernel (I : Finset ℕ) (w : ℕ → ℝ) (m j : ℕ) :=
  (∑ k ∈ I, w k * hinge k j) - hinge m j

/-- Identity (7.5) for any finite mixing law with integer mean. -/
theorem mixture (n m : ℕ) (I : Finset ℕ) (w q : ℕ → ℝ)
    (hm : m ≤ n) (hI : ∀ k ∈ I, k ≤ n)
    (ht : ∑ k ∈ I, w k = 1) (hμ : ∑ k ∈ I, w k * (k:ℝ) = m) :
    q m - ∑ k ∈ I, w k * q k =
      ∑ i ∈ range n, kernel I w m (i+1) * bend q i := by
  simp only [kernel, sub_mul, sum_sub_distrib, sum_mul, mul_assoc]
  rw [sum_comm (s := range n), reconstruct n m q hm]
  have h : ∀ k ∈ I, ∑ i ∈ range n, w k * (hinge k (i+1) * bend q i) =
      w k * q 0 + w k * (k:ℝ) * (q 1 - q 0) - w k * q k := by
    intro k hk
    rw [← mul_sum, reconstruct n k q (hI k hk)]
    ring
  rw [sum_congr rfl h, sum_sub_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, ht, hμ]
  ring

theorem kernel_bounds (I : Finset ℕ) (w : ℕ → ℝ) (m j : ℕ)
    (hw : ∀ k ∈ I, 0 ≤ w k) (ht : ∑ k ∈ I, w k = 1)
    (hμ : ∑ k ∈ I, w k * (k:ℝ) = m) :
    0 ≤ kernel I w m j ∧
    kernel I w m j ≤ ∑ k ∈ I, w k * (if j < k then (k:ℝ)-m else 0) := by
  unfold kernel hinge
  constructor
  · apply sub_nonneg.mpr
    apply max_le
    · have h := sum_le_sum (s := I) (fun k hk =>
        mul_le_mul_of_nonneg_left (le_max_left ((k:ℝ)-j) 0) (hw k hk))
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hμ, ht, one_mul] at h
      exact h
    · exact sum_nonneg (fun k hk => mul_nonneg (hw k hk) (le_max_right _ _))
  · have h := sum_le_sum (s := I) (f := fun k => w k * (max ((k:ℝ)-j) 0 - max ((m:ℝ)-j) 0))
        (g := fun k => w k * (if j < k then (k:ℝ)-m else 0)) (by
      intro k hk
      apply mul_le_mul_of_nonneg_left _ (hw k hk)
      split
      · rename_i h
        have hj : (j:ℝ) < k := by exact_mod_cast h
        rw [max_eq_left (sub_nonneg.mpr hj.le)]
        linarith [le_max_left ((m:ℝ)-j) 0]
      · rename_i h
        have hj : (k:ℝ) ≤ j := by exact_mod_cast le_of_not_gt h
        rw [max_eq_right (sub_nonpos.mpr hj)]
        linarith [le_max_right ((m:ℝ)-j) 0])
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, ht, one_mul] at h
    exact h

/-- Deconditioning by a uniform curvature bound. The first summand on the
right of (7.4) can be handled by retaining the event in the weights instead. -/
theorem variance_transfer (n m : ℕ) (I : Finset ℕ) (w q : ℕ → ℝ) (C : ℝ)
    (hm : m ≤ n) (hI : ∀ k ∈ I, k ≤ n) (hw : ∀ k ∈ I, 0 ≤ w k)
    (ht : ∑ k ∈ I, w k = 1) (hμ : ∑ k ∈ I, w k * (k:ℝ) = m)
    (hc : ∀ i ∈ range n, bend q i ≤ C) :
    q m - ∑ k ∈ I, w k * q k ≤ C/2 * ∑ k ∈ I, w k * ((k:ℝ)-m)^2 := by
  let v (k : ℕ) := q k + C/2 * ((k:ℝ)-m)^2
  have h : q m - ∑ k ∈ I, w k * v k ≤ 0 := by
    have hv : q m = v m := by simp [v]
    rw [hv, mixture n m I w v hm hI ht hμ]
    apply sum_nonpos
    intro i hi
    apply mul_nonpos_of_nonneg_of_nonpos (kernel_bounds I w m (i+1) hw ht hμ).1
    have hb : bend v i = bend q i - C := by
      unfold bend
      dsimp [v]
      push_cast
      ring
    rw [hb]
    exact sub_nonpos.mpr (hc i hi)
  simp only [v, mul_add, mul_left_comm (w _) (C/2), sum_add_distrib, ← mul_sum] at h
  linarith

/-- A single term of the event-dependent estimate after the index shift. -/
theorem weighted_step (u q r a b M C e x : ℝ)
    (hu : 0 ≤ u) (hq : 0 ≤ q) (hr : 0 ≤ r) (hc : 0 ≤ C)
    (ha : u ≤ M*a) (hb : u ≤ M*b) (hx : x ≤ C*(q+r) + e) :
    u*x ≤ C*M*(a*q+b*r) + u*e := by
  linarith [mul_le_mul_of_nonneg_left hx hu,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha hq) hc,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb hr) hc]

end SliceCurvature
