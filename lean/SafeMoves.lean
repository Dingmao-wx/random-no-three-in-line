import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite path comparison in Section 2 of What isolated vertices reveal about sample size.
The walks may have different stopping times. f i is read before the move,
g (i+1) afterwards. No lower bound on the safe fractions at the last set. -/
noncomputable section
namespace SafeMoves
open Finset

variable {α : Type*}

def variation (f g : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ range n, (|f (i+1) - f i| + |g (i+1) - g i|)

theorem variation_nonneg (f g : ℕ → ℝ) (n : ℕ) :
    0 ≤ variation f g n := by
  unfold variation
  exact sum_nonneg (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))

theorem displacement (f : ℕ → ℝ) (i n : ℕ) (hi : i ≤ n) :
    |f i - f 0| ≤ ∑ j ∈ range n, |f (j+1) - f j| := by
  have ht := abs_sum_le_sum_abs (fun j => f (j+1) - f j) (range i)
  rw [sum_range_sub] at ht
  exact ht.trans (sum_le_sum_of_subset_of_nonneg (range_mono hi) (fun _ _ _ => abs_nonneg _))

theorem next_fraction (f g : ℕ → ℝ) (i n : ℕ) (hi : i < n) :
    g (i+1) - f i ≤ (g 0 - f 0) + variation f g n := by
  unfold variation
  rw [sum_add_distrib]
  linarith [(neg_le_abs (f i - f 0)).trans (displacement f i n hi.le),
    (le_abs_self (g (i+1) - g 0)).trans (displacement g (i+1) n hi)]

theorem step_bound (f g δ t : ℝ) (hd : 0 < δ) (hf : δ ≤ f)
    (ht : 0 ≤ t) (h : g - f ≤ t) :
    g ≤ f * Real.exp (t/δ) := by
  have hf0 : 0 < f := hd.trans_le hf
  have ha := mul_le_mul_of_nonneg_right hf (div_nonneg ht hd.le)
  rw [mul_div_cancel₀ _ hd.ne'] at ha
  linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t/δ)) hf0.le]

/-- The hypothesis on unrestricted path masses follows from uniform incidence
on the Boolean lattice. The constant also allows a first bad visit at time zero. -/
theorem prefix_bound (f g : ℕ → ℝ) (n h : ℕ) (δ u v p q : ℝ)
    (hn : n ≤ h) (hd : 0 < δ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hq : 0 ≤ q) (hf : ∀ i < n, δ ≤ f i) (hg : ∀ i < n, 0 ≤ g (i+1))
    (hb : g 0 - f 0 ≤ u) (hc : variation f g n ≤ v)
    (hm : p * (∏ i ∈ range n, f i) = q * ∏ i ∈ range n, g (i+1)) :
    p ≤ q * Real.exp (h * ((u+v)/δ)) := by
  have hp : 0 < ∏ i ∈ range n, f i :=
    prod_pos (fun i hi => hd.trans_le (hf i (mem_range.mp hi)))
  have hs : (∏ i ∈ range n, g (i+1)) ≤
      ∏ i ∈ range n, (f i * Real.exp ((u+v)/δ)) := by
    refine prod_le_prod (fun i hi => hg i (mem_range.mp hi)) ?_
    intro i hi
    have hi' := mem_range.mp hi
    exact step_bound _ _ _ _ hd (hf i hi') (add_nonneg hu hv)
      ((next_fraction f g i n hi').trans (add_le_add hb hc))
  rw [prod_mul_distrib, prod_const, card_range, ← Real.exp_nat_mul] at hs
  have he : Real.exp (n * ((u+v)/δ)) ≤ Real.exp (h * ((u+v)/δ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hn)
      (div_nonneg (add_nonneg hu hv) hd.le))
  apply le_of_mul_le_mul_right _ hp
  rw [hm, mul_assoc, mul_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_left
    (hs.trans (mul_le_mul_of_nonneg_left he hp.le)) hq

/-- Expected variation controls discarded mass even if the reverse walk has
large total mass on high-variation paths. q can be zero there. -/
theorem discard_cost (I : Finset α) (p q V : α → ℝ) (v K : ℝ)
    (hv : 0 < v) (hK : 0 ≤ K)
    (hp : ∀ i ∈ I, 0 ≤ p i) (hq : ∀ i ∈ I, 0 ≤ q i)
    (hn : ∀ i ∈ I, 0 ≤ V i)
    (hcost : 4 * (∑ i ∈ I, p i * V i) ≤ v * ∑ i ∈ I, p i)
    (h : ∀ i ∈ I, V i ≤ v → p i ≤ q i * K) :
    3 * (∑ i ∈ I, p i) ≤ 4 * ((∑ i ∈ I, q i) * K) := by
  have ht : ∀ i ∈ I, p i * v ≤ (q i * K) * v + p i * V i := by
    intro i hi
    by_cases h1 : V i ≤ v
    · exact (mul_le_mul_of_nonneg_right (h i hi h1) hv.le).trans
        (le_add_of_nonneg_right (mul_nonneg (hp i hi) (hn i hi)))
    · exact (mul_le_mul_of_nonneg_left (le_of_not_ge h1) (hp i hi)).trans
        (le_add_of_nonneg_left (mul_nonneg (mul_nonneg (hq i hi) hK) hv.le))
  have hs := sum_le_sum ht
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_mul] at hs
  apply le_of_mul_le_mul_right _ hv
  linarith

/-- Each stopped reverse path is charged to a failure time or to success.
The hypotheses bound the total reverse probability charged to each class. -/
theorem terminal_budget (I : Finset α) (q : α → ℝ) (bad : ℕ → α → ℝ)
    (good : α → ℝ) (h : ℕ) (ε Q : ℝ)
    (hpart : ∀ i ∈ I, q i ≤ good i + ∑ j ∈ range (h+1), bad j i)
    (hgood : ∑ i ∈ I, good i ≤ Q)
    (hbad : ∀ j ≤ h, ∑ i ∈ I, bad j i ≤ ε) :
    ∑ i ∈ I, q i ≤ Q + (h+1:ℝ)*ε := by
  have ht := sum_le_sum hpart
  rw [sum_add_distrib, sum_comm (s := I)] at ht
  refine ht.trans (add_le_add hgood ?_)
  calc
    _ ≤ ∑ _j ∈ range (h+1), ε := sum_le_sum (fun j hj =>
      hbad j (Nat.le_of_lt_succ (mem_range.mp hj)))
    _ = _ := by simp [nsmul_eq_mul]

/-- Finite mass version of Lemma 2.1. Take v = 4 L h / m.
p, q are the two path measures with their starting masses included. -/
theorem path_comparison (I : Finset α) (p q : α → ℝ)
    (f g : α → ℕ → ℝ) (n : α → ℕ) (h : ℕ) (δ u v T : ℝ)
    (hd : 0 < δ) (hu : 0 ≤ u) (hv : 0 < v)
    (hp : ∀ j ∈ I, 0 ≤ p j) (hq : ∀ j ∈ I, 0 ≤ q j)
    (hn : ∀ j ∈ I, n j ≤ h)
    (hf : ∀ j ∈ I, ∀ i < n j, δ ≤ f j i)
    (hg : ∀ j ∈ I, ∀ i < n j, 0 ≤ g j (i+1))
    (hb : ∀ j ∈ I, g j 0 - f j 0 ≤ u)
    (hm : ∀ j ∈ I, p j * (∏ i ∈ range (n j), f j i) =
        q j * ∏ i ∈ range (n j), g j (i+1))
    (hcost : 4 * (∑ j ∈ I, p j * variation (f j) (g j) (n j)) ≤
        v * ∑ j ∈ I, p j)
    (hterm : ∑ j ∈ I, q j ≤ T) :
    ∑ j ∈ I, p j ≤ 2 * Real.exp (h * ((u+v)/δ)) * T := by
  have he := Real.exp_pos ((h:ℝ)*((u+v)/δ))
  have ht := discard_cost I p q (fun j => variation (f j) (g j) (n j)) v _
    hv he.le hp hq (fun j _ => variation_nonneg _ _ _) hcost
    (fun j hj hc => prefix_bound _ _ _ _ _ _ _ _ _ (hn j hj) hd hu hv.le
      (hq j hj) (hf j hj) (hg j hj) (hb j hj) hc (hm j hj))
  have hm' := mul_le_mul_of_nonneg_right hterm he.le
  linarith [sum_nonneg hp]

/-- Local detailed balance suffices for reversal at every stopping length.
s i is the uniform mass of the set at time i. -/
theorem reverse_chain (s a b : ℕ → ℝ) (n : ℕ)
    (hs : ∀ i < n, s i * a i = s (i+1) * b i) :
    s 0 * (∏ i ∈ range n, a i) = s n * ∏ i ∈ range n, b i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ih (fun i hi => hs i (Nat.lt_succ_of_lt hi))
    rw [prod_range_succ, prod_range_succ, ← mul_assoc, h,
        mul_right_comm, hs n (Nat.lt_succ_self n)]
    ring

/-- For a uniform upward move and the corresponding downward move,
the equality is the standard double count of incidences. -/
theorem slice_step (N j : ℕ) (_hj : j < N) :
    (1 / (N.choose j : ℝ)) * (1 / ((N-j : ℕ) : ℝ)) =
    (1 / (N.choose (j+1) : ℝ)) * (1 / ((j+1 : ℕ) : ℝ)) := by
  have h : N.choose j * (N-j) = N.choose (j+1) * (j+1) := by
    exact (Nat.choose_succ_right_eq N j).symm
  have hr : (N.choose j : ℝ) * ((N-j : ℕ) : ℝ) =
      (N.choose (j+1) : ℝ) * ((j+1 : ℕ) : ℝ) := by exact_mod_cast h
  rw [div_mul_div_comm, div_mul_div_comm, hr]

/-- Equality of unrestricted masses survives stepwise restriction to safe
choices. The same edge weight is obtained by multiplying a safe transition
by the safe fraction at the corresponding endpoint. -/
theorem unrestricted_balance (n : ℕ) (u v : ℝ) (a b f g : ℕ → ℝ)
    (h : u * (∏ i ∈ range n, (a i * f i)) =
         v * (∏ i ∈ range n, (b i * g (i+1)))) :
    (u * ∏ i ∈ range n, a i) * (∏ i ∈ range n, f i) =
    (v * ∏ i ∈ range n, b i) * (∏ i ∈ range n, g (i+1)) := by
  simpa only [prod_mul_distrib, mul_assoc] using h

/-- Costs for paths stopped before time i are filled in with zero. -/
theorem variation_budget (I : Finset α) (p V : α → ℝ)
    (cost : α → ℕ → ℝ) (h : ℕ) (L : ℝ)
    (ht : ∀ j ∈ I, V j = ∑ i ∈ range h, cost j i)
    (hs : ∀ i < h, ∑ j ∈ I, p j * cost j i ≤ L * ∑ j ∈ I, p j) :
    4 * (∑ j ∈ I, p j * V j) ≤ (4*h*L) * ∑ j ∈ I, p j := by
  have he : (∑ j ∈ I, p j * V j) = ∑ i ∈ range h, ∑ j ∈ I, p j * cost j i := by
    rw [sum_comm (s := range h)]
    apply sum_congr rfl
    intro j hj
    rw [ht j hj, mul_sum]
  rw [he]
  have hh := sum_le_sum (s := range h) (fun i hi => hs i (mem_range.mp hi))
  rw [sum_const, card_range, nsmul_eq_mul] at hh
  linarith

/-- The starting event is split before averaging lengths. The selected band
has total weight at least b and contributes at most P to the mixture. -/
theorem band_transfer (I : Finset α) (w Q : α → ℝ) (b K ε P M A : ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hb : b ≤ ∑ i ∈ I, w i)
    (h1 : ∑ i ∈ I, w i ≤ 1) (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hP : ∑ i ∈ I, w i * Q i ≤ P) (hM : 0 ≤ M) (hs : M ≤ 2*A)
    (h : ∀ i ∈ I, A ≤ K * (Q i + ε)) :
    b * M ≤ 2*K*(P+ε) := by
  have ht : ∀ i ∈ I, w i * M ≤ (2*K)*(w i * Q i + w i * ε) := by
    intro i hi
    rw [← mul_add, mul_left_comm (2*K)]
    exact mul_le_mul_of_nonneg_left (by linarith [h i hi]) (hw i hi)
  have hu := sum_le_sum ht
  rw [← sum_mul, ← mul_sum, sum_add_distrib, ← sum_mul] at hu
  refine (mul_le_mul_of_nonneg_right hb hM).trans (hu.trans ?_)
  exact mul_le_mul_of_nonneg_left (add_le_add hP (mul_le_of_le_one_left hε h1))
    (by positivity)

/-- A uniform one-sided probability comparison forces a TV gap via an
event of maximal positive discrepancy. -/
theorem overlap (a b C e : ℝ) (ha : a ≤ 1) (hC : 1 ≤ C) (h : a ≤ C*b+e) :
    1-e ≤ C*(1-(a-b)) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hC) (sub_nonneg.mpr ha)]

end SafeMoves
