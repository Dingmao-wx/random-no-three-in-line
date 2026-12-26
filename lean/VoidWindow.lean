import ConditioningMass
import Mathlib.Topology.Instances.Real.Lemmas

namespace Conditioning
open Finset Filter Topology

/-- A finite certificate for the two sums in the normalization argument.
x is the scaled void mass at size j. F and B are scaled void masses at
j+t-i and j-i. The laws P and Q are evaluated at sizes j+t and j.
All absolute errors inside a level are measured in units of w i. -/
structure VoidWindow (x e : ℝ) where
  t : Finset ℕ
  w : ℕ → ℝ
  F : ℕ → ℝ
  B : ℕ → ℝ
  P : ℕ → ℝ
  Q : ℕ → ℝ
  x0 : 0 ≤ x
  w0 : ∀ i ∈ t, 0 ≤ w i
  wlo : 1-e ≤ ∑ i ∈ t, w i
  whi : (∑ i ∈ t, w i) ≤ 1
  phi : (∑ i ∈ t, P i) ≤ 1
  qlo : 1-e ≤ ∑ i ∈ t, Q i
  forward : ∀ i ∈ t, (1-e)*x-e ≤ F i
  backward : ∀ i ∈ t, (1-e)*B i ≤ x+e
  lower : ∀ i ∈ t, w i * ((1-e)*F i-e) ≤ P i
  upper : ∀ i ∈ t, Q i ≤ w i * ((1+e)*B i+e)

variable {x e : ℝ}

theorem VoidWindow.high (c : VoidWindow x e) (he : 0 ≤ e) (hs : e ≤ 1/8) :
    (1-3*e)*x ≤ 1+2*e := by
  have h1 : 0 ≤ 1-e := by linarith
  have h2 : 0 ≤ 1-2*e := by linarith
  have aux : (∑ i ∈ c.t, c.w i * ((1-2*e)*x-2*e)) ≤ 1 := by
    refine le_trans (sum_le_sum ?_) c.phi
    intro i hi
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (c.w0 i hi)) (c.lower i hi)
    have h := mul_le_mul_of_nonneg_left (c.forward i hi) h1
    linarith [mul_nonneg (sq_nonneg e) c.x0, sq_nonneg e]
  rw [← sum_mul, mul_sub] at aux
  have a := mul_le_mul_of_nonneg_right c.wlo (mul_nonneg h2 c.x0)
  have b := mul_le_mul_of_nonneg_right c.whi (show 0 ≤ 2*e by linarith)
  linarith [mul_nonneg (sq_nonneg e) c.x0]

theorem VoidWindow.low (c : VoidWindow x e) (he : 0 ≤ e) (hs : e ≤ 1/8) :
    1-4*e ≤ (1+e)*x := by
  have h1 : 0 ≤ 1-e := by linarith
  have h2 : 0 ≤ 1+e := by linarith
  have aux : (1-e)*(1-e) ≤ (∑ i ∈ c.t, c.w i) * ((1+e)*x+2*e) := by
    refine le_trans (mul_le_mul_of_nonneg_left c.qlo h1) ?_
    rw [mul_sum, sum_mul]
    apply sum_le_sum
    intro i hi
    refine le_trans (mul_le_mul_of_nonneg_left (c.upper i hi) h1) ?_
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (c.w0 i hi)
    linarith [mul_le_mul_of_nonneg_left (c.backward i hi) h2]
  have h := mul_le_mul_of_nonneg_right c.whi
    (add_nonneg (mul_nonneg h2 c.x0) (show 0 ≤ 2*e by linarith))
  linarith [sq_nonneg e]

theorem VoidWindow.bound (c : VoidWindow x e) (he : 0 ≤ e) (hs : e ≤ 1/8) :
    |x-1| ≤ 8*e := by
  apply abs_le.mpr
  constructor
  · by_contra! h
    linarith [c.low he hs, mul_nonpos_of_nonneg_of_nonpos he
      (show x-1 ≤ 0 by linarith)]
  · by_contra! h
    have pos : 0 < 1-3*e := by linarith
    linarith [c.high he hs, mul_lt_mul_of_pos_left h pos,
      mul_nonneg he (show 0 ≤ 1-8*e by linarith)]

/-- The window may depend on the requested accuracy and on the index.
No convergence rate or common cutoff is required. -/
theorem void_limit {ι : Type*} {l : Filter ι} {X : ι → ℝ}
    (h : ∀ e : ℝ, 0 < e → e ≤ 1/8 → ∀ᶠ n in l, Nonempty (VoidWindow (X n) e)) :
    Tendsto X l (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let e : ℝ := min (ε/16) (1/8)
  have he : 0 < e := lt_min (by linarith) (by norm_num)
  have hs : e ≤ 1/8 := min_le_right _ _
  filter_upwards [h e he hs] with n hn
  obtain ⟨c⟩ := hn
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (c.bound he.le hs) (by linarith [show e ≤ ε/16 from min_le_left _ _])

/-- Here a is the target level probability (e.g. the Poisson mass),
while the reference measure R has total a*x. The exceptional budget
uses a directly, before knowing that the reference total is comparable. -/
theorem VoidWindow.transfer (c : VoidWindow x e) (he : 0 ≤ e) (hs : e ≤ 1/16)
    {α : Type*} (t : Finset α) (P R : α → ℝ) (good : α → Prop) [DecidablePred good]
    {a : ℝ} (ha : 0 < a) (hR : (∑ i ∈ t, R i) = a*x)
    (hp : ∀ i ∈ t, 0 ≤ P i) (hr : ∀ i ∈ t, 0 ≤ R i)
    (hg : ∀ i ∈ t, good i → |P i - R i| ≤ e * R i)
    (hb : (∑ i ∈ t.filter (fun i => ¬ good i), (P i + R i)) ≤ e*a) :
    0 < (∑ i ∈ t, P i) ∧
    |(∑ i ∈ t, P i) / a - 1| ≤ 11*e ∧
    (∑ i ∈ t, |P i / (∑ j ∈ t, P j) - R i / (∑ j ∈ t, R j)|) ≤ 6*e := by
  obtain ⟨lo, hi⟩ := abs_le.mp (c.bound he (by linarith))
  have hmin : a/2 ≤ ∑ i ∈ t, R i := by
    rw [hR]
    linarith [mul_le_mul_of_nonneg_left (show 1/2 ≤ x by linarith) ha.le]
  have hmax : (∑ i ∈ t, R i) ≤ 2*a := by
    rw [hR]
    linarith [mul_le_mul_of_nonneg_left (show x ≤ 2 by linarith) ha.le]
  have hb' : (∑ i ∈ t.filter (fun i => ¬ good i), (P i + R i)) ≤
      (2*e) * ∑ i ∈ t, R i := by
    linarith [mul_le_mul_of_nonneg_left hmin he]
  obtain ⟨pos, norm⟩ := rare_comparison t P R good he (by linarith : e+2*e < 1)
    hp hr (by linarith) hg hb'
  refine ⟨pos, ?_, by linarith⟩
  have err := (total_error t P R).trans (split_error t P R good he hp hr hg hb)
  obtain ⟨l, u⟩ := abs_le.mp err
  have hmul := mul_le_mul_of_nonneg_left hmax he
  have hlow := mul_le_mul_of_nonneg_left lo ha.le
  have hupp := mul_le_mul_of_nonneg_left hi ha.le
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ ha, div_le_iff₀ ha]
  constructor <;> linarith

/-- Certify the lower window mass directly from a first moment.
The support may strictly contain the chosen window. -/
theorem window_mass (s : Finset ℕ) (q : ℕ → ℝ) (k : ℕ)
    (hq : ∀ i ∈ s, 0 ≤ q i) (ht : (∑ i ∈ s, q i) = 1)
    (hm : (∑ i ∈ s, (i : ℝ)*q i) ≤ (k+1 : ℝ)*e) :
    1-e ≤ ∑ i ∈ s.filter (fun i => i ≤ k), q i := by
  have h : (k+1 : ℝ) * ((∑ i ∈ s, q i) - ∑ i ∈ s.filter (fun i => i ≤ k), q i)
      ≤ (k+1 : ℝ)*e := by
    refine le_trans ?_ hm
    rw [sum_filter, ← sum_sub_distrib, mul_sum]
    apply sum_le_sum
    intro i hi
    split_ifs with h
    · rw [sub_self, mul_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (hq i hi)
    · rw [sub_zero]
      have hk : k+1 ≤ i := by omega
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (hq i hi)
  rw [ht] at h
  linarith [le_of_mul_le_mul_left h (show 0 < (k+1 : ℝ) by
    linarith [Nat.cast_nonneg (α := ℝ) k])]

end Conditioning
