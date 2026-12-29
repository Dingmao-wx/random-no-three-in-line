import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Finite conditional Laplace bounds and displacement estimates for Section 8.7. -/
open Finset
namespace Conditioning.EdgeResponse
noncomputable section

theorem exp_error {s : ℝ} (hs : 0 ≤ s) :
    |(1-s) - Real.exp (-s)| ≤ s^2 := by
  have hl := Real.add_one_le_exp (-s)
  rw [abs_of_nonpos (by linarith : 1-s-Real.exp (-s) ≤ 0)]
  have h : Real.exp (-s) ≤ 1-s+s^2 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    have hp : 0 ≤ 1-s+s^2 := by nlinarith [sq_nonneg (s-1/2)]
    have hq := mul_le_mul_of_nonneg_left (Real.add_one_le_exp s) hp
    nlinarith [show 0 ≤ s^3 by positivity]
  linarith

theorem exp_lipschitz {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a-b| := by
  have aux : ∀ x y : ℝ, 0 ≤ x → Real.exp (-x) - Real.exp (-y) ≤ |x-y| := by
    intro x y hx
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x-y)) (Real.exp_pos (-x)).le
    rw [← Real.exp_add, show -x+(x-y) = -y by ring] at h
    have h₁ := mul_le_mul_of_nonneg_left (neg_le_abs (x-y)) (Real.exp_pos (-x)).le
    have h₂ := mul_le_mul_of_nonneg_right
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)) (abs_nonneg (x-y))
    linarith
  exact abs_sub_le_iff.mpr ⟨aux a b ha, by rw [abs_sub_comm]; exact aux b a hb⟩

theorem deficit_product {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (hp : ∀ i ∈ s, p i ∈ Set.Icc (0:ℝ) 1) :
    |(∏ i ∈ s, p i) - Real.exp (-(∑ i ∈ s, (1-p i)))| ≤
      ∑ i ∈ s, (1-p i)^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have pi := hp i (mem_insert_self _ _)
    have ps : ∀ j ∈ s, p j ∈ Set.Icc (0:ℝ) 1 :=
      fun j hj => hp j (mem_insert_of_mem hj)
    have hx := exp_error (sub_nonneg.mpr pi.2)
    rw [sub_sub_cancel] at hx
    have hsum : 0 ≤ ∑ j ∈ s, (1-p j) := sum_nonneg fun j hj => sub_nonneg.mpr (ps j hj).2
    have h₁ := mul_le_mul_of_nonneg_left (ih ps) pi.1
    have h₂ := mul_le_of_le_one_left (sum_nonneg
      (fun j (_ : j ∈ s) => sq_nonneg (1-p j))) pi.2
    have h₃ := mul_le_of_le_one_right (abs_nonneg (p i - Real.exp (-(1-p i))))
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hsum))
    rw [prod_insert hi, sum_insert hi, sum_insert hi, neg_add, Real.exp_add]
    apply le_trans (abs_sub_le _ (p i * Real.exp (-(∑ j ∈ s, (1-p j)))) _)
    rw [← mul_sub, ← sub_mul, abs_mul, abs_mul, abs_of_nonneg pi.1,
        abs_of_pos (Real.exp_pos _)]
    linarith

variable {Ω Λ : Type*} [Fintype Ω] [Fintype Λ] [DecidableEq Λ]

/-- A prefix is encoded by a label. Its mean identity is stated without
division by the probability of the prefix. -/
def Averaged (μ B : Ω → ℝ) (label : Ω → Λ) (p : Λ → ℝ) : Prop :=
  ∀ l, ∑ x with label x = l, μ x * B x = (∑ x with label x = l, μ x) * p l

theorem divide_prefix {μ B : Ω → ℝ} {label : Ω → Λ} {p : Λ → ℝ}
    (hm : Averaged μ B label p) (hp : ∀ l, 0 < p l) (a : Λ → ℝ) :
    ∑ x, μ x * (a (label x) * (B x / p (label x))) =
      ∑ x, μ x * a (label x) := by
  rw [← sum_fiberwise univ label, ← sum_fiberwise univ label (fun x => μ x * a (label x))]
  apply sum_congr rfl
  intro l _
  calc
    _ = (∑ x with label x = l, μ x * B x) * (a l / p l) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro x hx
      rw [(mem_filter.mp hx).2]
      ring
    _ = (∑ x with label x = l, μ x) * a l := by
      rw [hm l]
      have h := hp l
      field_simp
      ring
    _ = _ := by
      rw [sum_mul]
      apply sum_congr rfl
      intro x hx
      rw [(mem_filter.mp hx).2]

variable (μ : Ω → ℝ) (B : ℕ → Ω → ℝ) (label : ℕ → Ω → Λ) (p : ℕ → Λ → ℝ)

def ratio (n : ℕ) (x : Ω) : ℝ := ∏ i ∈ range n, B i x / p i (label i x)

/-- Only the past product needs to be determined by the current label. -/
def Past (n : ℕ) : Prop :=
  ∀ i < n, ∃ a : Λ → ℝ, ∀ x, ratio B label p i x = a (label i x)

theorem unit_mean (n : ℕ) (hμ : ∑ x, μ x = 1)
    (hm : ∀ i < n, Averaged μ (B i) (label i) (p i))
    (hp : ∀ i < n, ∀ l, 0 < p i l) (ha : Past B label p n) :
    ∑ x, μ x * ratio B label p n x = 1 := by
  induction n with
  | zero => simpa [ratio] using hμ
  | succ n ih =>
    obtain ⟨a,he⟩ := ha n (Nat.lt_succ_self n)
    have step : ∀ x, ratio B label p (n+1) x =
        a (label n x) * (B n x / p n (label n x)) := by
      intro x
      rw [← he]
      exact prod_range_succ _ n
    simp_rw [step]
    rw [divide_prefix (hm n (Nat.lt_succ_self n)) (hp n (Nat.lt_succ_self n)) a]
    simp_rw [← he]
    exact ih (fun i hi => hm i (Nat.lt_succ_of_lt hi))
      (fun i hi => hp i (Nat.lt_succ_of_lt hi))
      (fun i hi => ha i (Nat.lt_succ_of_lt hi))

omit [Fintype Ω] [Fintype Λ] [DecidableEq Λ] in
theorem undo_ratio (n : ℕ) (x : Ω) (hp : ∀ i < n, ∀ l, 0 < p i l) :
    (∏ i ∈ range n, B i x) = ratio B label p n x * ∏ i ∈ range n, p i (label i x) := by
  unfold ratio
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun i hi => (div_mul_cancel₀ _ (hp i (mem_range.mp hi) _).ne').symm

omit [Fintype Ω] [Fintype Λ] [DecidableEq Λ] in
theorem ratio_nonneg (n : ℕ) (x : Ω) (hp : ∀ i < n, ∀ l, 0 < p i l)
    (hb : ∀ i < n, ∀ y, 0 ≤ B i y) : 0 ≤ ratio B label p n x :=
  prod_nonneg fun i hi => div_nonneg (hb i (mem_range.mp hi) x) (hp i (mem_range.mp hi) _).le

theorem path_bound {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (hp : ∀ i ∈ s, p i ∈ Set.Icc (0:ℝ) 1) (a : ℝ) (ha : 0 ≤ a) :
    |(∏ i ∈ s, p i) - Real.exp (-a)| ≤
      (∑ i ∈ s, (1-p i)^2) + |(∑ i ∈ s, (1-p i)) - a| :=
  (abs_sub_le _ (Real.exp (-(∑ i ∈ s, (1-p i)))) _).trans
    (add_le_add (deficit_product s p hp)
      (exp_lipschitz (sum_nonneg (fun i hi => sub_nonneg.mpr (hp i hi).2)) ha))

/-- Finite Laplace comparison under a prefix-dependent change of measure.
The error on the right is averaged using the normalised tilted law. -/
theorem laplace (n : ℕ) (a : ℝ) (ha : 0 ≤ a) (hμ : ∑ x, μ x = 1) (hpos : ∀ x, 0 ≤ μ x)
    (hm : ∀ i < n, Averaged μ (B i) (label i) (p i))
    (hp : ∀ i < n, ∀ l, 0 < p i l) (hu : ∀ i < n, ∀ l, p i l ≤ 1)
    (hb : ∀ i < n, ∀ y, 0 ≤ B i y) (hprev : Past B label p n) :
    |(∑ x, μ x * ∏ i ∈ range n, B i x) - Real.exp (-a)| ≤
      ∑ x, μ x * ratio B label p n x *
        ((∑ i ∈ range n, (1-p i (label i x))^2) +
        |(∑ i ∈ range n, (1-p i (label i x))) - a|) := by
  have one := unit_mean μ B label p n hμ hm hp hprev
  have eq : (∑ x, μ x * ∏ i ∈ range n, B i x) - Real.exp (-a) =
      ∑ x, μ x * ratio B label p n x *
        ((∏ i ∈ range n, p i (label i x)) - Real.exp (-a)) := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib, ← sum_mul, one, one_mul]
    congr 1
    apply sum_congr rfl
    intro x _
    rw [undo_ratio B label p n x hp, mul_assoc]
  rw [eq]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro x _
  have hn := mul_nonneg (hpos x) (ratio_nonneg B label p n x hp hb)
  rw [abs_mul, abs_of_nonneg hn]
  exact mul_le_mul_of_nonneg_left (path_bound _ (fun i => p i (label i x))
    (fun i hi => ⟨(hp i (mem_range.mp hi) _).le, hu i (mem_range.mp hi) _⟩) a ha) hn

/-- The separation bound behind the summable exceptional intervals. -/
theorem hidden {b d g L C : ℝ} (hb : 0 < b) (hd : 0 < d) (hl : 0 < L)
    (space : 1 ≤ b*d*g) (size : g*d^2*L ≤ C) :
    d*L ≤ b*C := by
  have h := mul_le_mul_of_nonneg_right space (mul_pos hd hl).le
  have k := mul_le_mul_of_nonneg_left size hb.le
  nlinarith

theorem missed_mass {b d L C R e : ℝ} (hb : 0 < b) (hd : 0 < d) (hl : 0 < L)
    (hr : 0 ≤ R)
    (h : d*L ≤ b*C) (he : e ≤ R/b^2) : e ≤ R*C^2/(d^2*L^2) := by
  apply he.trans
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2) hr
  nlinarith

theorem union_loss {u δ k b m : ℝ} (hδ : 0 ≤ δ)
    (h : δ*k - δ*m - 2*δ ≤ u) (hm : m ≤ b) :
    δ*(k-b-2) ≤ u := by
  nlinarith

theorem displacement {H g ε z : ℝ} (he : |H - (1+g)| ≤ ε) :
    (z-1+ε < g → z < H) ∧ (z < H → z-1-ε < g) := by
  obtain ⟨a,b⟩ := abs_le.mp he
  constructor <;> intro <;> linarith

open Filter in
/-- Row spaces and digit alphabets may grow. The error hypothesis is an
L¹ bound under the tilted laws. No independence within a row is needed. -/
theorem laplace_limit {X Y : ℕ → Type*}
    [∀ j, Fintype (X j)] [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]
    (m : ℕ → ℕ) (w : ∀ j, X j → ℝ) (f : ∀ j, ℕ → X j → ℝ)
    (l : ∀ j, ℕ → X j → Y j) (q : ∀ j, ℕ → Y j → ℝ)
    (a : ℝ) (ha : 0 ≤ a)
    (hw : ∀ j, ∑ x, w j x = 1) (hn : ∀ j x, 0 ≤ w j x)
    (hm : ∀ j, ∀ i < m j, Averaged (w j) (f j i) (l j i) (q j i))
    (hq : ∀ j, ∀ i < m j, ∀ y, 0 < q j i y) (hu : ∀ j, ∀ i < m j, ∀ y, q j i y ≤ 1)
    (hf : ∀ j, ∀ i < m j, ∀ x, 0 ≤ f j i x) (hpast : ∀ j, Past (f j) (l j) (q j) (m j))
    (herr : Tendsto (fun j => ∑ x, w j x * ratio (f j) (l j) (q j) (m j) x *
        ((∑ i ∈ range (m j), (1-q j i (l j i x))^2) +
        |(∑ i ∈ range (m j), (1-q j i (l j i x))) - a|)) atTop (nhds 0)) :
    Tendsto (fun j => ∑ x, w j x * ∏ i ∈ range (m j), f j i x)
      atTop (nhds (Real.exp (-a))) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp herr ε hε] with j hj
  rw [Real.dist_eq, sub_zero] at hj
  rw [Real.dist_eq]
  exact lt_of_le_of_lt
    (laplace (w j) (f j) (l j) (q j) (m j) a ha (hw j) (hn j)
      (hm j) (hq j) (hu j) (hf j) (hpast j)) ((le_abs_self _).trans_lt hj)

end
end Conditioning.EdgeResponse
