import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Finite line and merge identities, and the minimum of the limiting likelihood. -/
noncomputable section
namespace LongLineIsolation
open Finset Filter Topology
variable {ι : Type*}

def atMostOne (a : ℕ) (p : ℝ) := (1-p)^a * (1+(a:ℝ)*p)
def joining (a : ℕ) (p : ℝ) := 1 / ((1-p)^a * (1+(a:ℝ)*p)^2)
def response (a p : ℝ) := p*a / (1+p*a)

theorem joining_ratio (a : ℕ) (p : ℝ) (hp : 0 ≤ p) (hp' : p < 1) :
    (1-p)^a / atMostOne a p ^2 = joining a p := by
  unfold atMostOne joining
  have h : 0 < 1-p := by linarith
  field_simp
  ring

theorem line_score (a p : ℝ) (ha : 0 ≤ a) (hp : 0 ≤ p) (hp' : p < 1) :
    -a*p/(1-p) + a*p/(1+a*p) = -p/(1-p)*(a+1)*response a p := by
  unfold response
  have h : 0 < 1-p := by linarith
  field_simp
  ring

def pairs (n : ℕ) : ℝ := (n:ℝ)*(n-1:ℝ)/2
def triples (n : ℕ) : ℝ := (n:ℝ)*(n-1:ℝ)*(n-2:ℝ)/6
def gain (n : ℕ) (p : ℝ) := (if n = 0 then 1 else 1-p) - (1-p)^n

theorem pairs_nonneg (n : ℕ) : 0 ≤ pairs n := by
  cases n with
  | zero => norm_num [pairs]
  | succ n =>
    simp only [pairs, Nat.cast_succ, add_sub_cancel_right]
    positivity

theorem pair_step (n : ℕ) : pairs (n+1) = pairs n + n := by
  unfold pairs
  push_cast
  ring

theorem no_hit_lower (n : ℕ) (p : ℝ) (hp' : p ≤ 1) :
    1-(n:ℝ)*p ≤ (1-p)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have h := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hp')
    linarith [show 0 ≤ (n:ℝ)*p^2 by positivity]

theorem no_hit_upper (n : ℕ) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (1-p)^n ≤ 1-(n:ℝ)*p + pairs n * p^2 := by
  induction n with
  | zero => norm_num [pairs]
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, pair_step]
    have h := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hp')
    linarith [mul_nonneg (pairs_nonneg n) (pow_nonneg hp 3)]

theorem flag_bounds (n : ℕ) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    p*(pairs n-triples n)-p^2*pairs n ≤ gain n p ∧
      gain n p ≤ p*pairs n := by
  cases n with
  | zero => norm_num [pairs, triples, gain]
  | succ n =>
    have lo := no_hit_lower (n+1) p hp'
    have hi := no_hit_upper (n+1) p hp hp'
    rw [pair_step, Nat.cast_add, Nat.cast_one] at hi
    rw [Nat.cast_add, Nat.cast_one] at lo
    rw [gain, if_neg (Nat.succ_ne_zero n), pair_step]
    have small : pairs n ≤ triples (n+1) := by
      cases n with
      | zero => norm_num [pairs, triples]
      | succ n =>
        cases n with
        | zero => norm_num [pairs, triples]
        | succ n =>
          unfold pairs triples
          push_cast
          linarith [show 0 ≤ (n:ℝ)^3 by positivity, sq_nonneg (n:ℝ),
            Nat.cast_nonneg (α := ℝ) n]
    constructor
    · linarith [mul_le_mul_of_nonneg_left small hp]
    · linarith [mul_nonneg hp (pairs_nonneg n)]

theorem gain_nonneg (n : ℕ) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    0 ≤ gain n p := by
  by_cases hn : n = 0
  · simp [gain, hn]
  rw [gain, if_neg hn]
  exact sub_nonneg.mpr (pow_le_of_le_one (sub_nonneg.mpr hp') (by linarith) hn)

theorem merge_bounds (s : Finset ι) (w : ι → ℝ) (Z : ι → ℕ) (hw : ∀ i, 0 ≤ w i)
    (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    let g := ∑ i ∈ s, w i * gain (Z i) p
    let a := ∑ i ∈ s, w i * pairs (Z i)
    let b := ∑ i ∈ s, w i * triples (Z i)
    0 ≤ g ∧ p*(a-b)-p^2*a ≤ g ∧ g ≤ p*a := by
  dsimp only
  refine ⟨sum_nonneg (fun i _ => mul_nonneg (hw i) (gain_nonneg _ p hp hp')), ?_, ?_⟩
  · rw [← sum_sub_distrib, mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    linarith [mul_le_mul_of_nonneg_left (flag_bounds (Z i) p hp hp').1 (hw i)]
  · rw [mul_sum]
    apply sum_le_sum
    intro i _
    linarith [mul_le_mul_of_nonneg_left (flag_bounds (Z i) p hp hp').2 (hw i)]

def multiplier (t : ℝ) := Real.exp t / (1+t)^2

theorem multiplier_at_one : multiplier 1 = Real.exp 1 / 4 := by
  norm_num [multiplier]

theorem strict_minimum (t : ℝ) (ht : 0 ≤ t) (hne : t ≠ 1) :
    Real.exp 1 / 4 < multiplier t := by
  have h := Real.add_one_lt_exp (x := (t-1)/2) (by intro e; apply hne; linarith)
  have hs : ((1+t)/2)^2 < (Real.exp ((t-1)/2))^2 := by
    exact pow_lt_pow_left₀ (by linarith) (by positivity) (by decide)
  have he : Real.exp t = Real.exp 1 * (Real.exp ((t-1)/2))^2 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  unfold multiplier
  rw [he, div_lt_div_iff₀ (by norm_num) (by positivity)]
  linarith [mul_lt_mul_of_pos_left hs (Real.exp_pos 1)]


theorem neglog_bounds (p : ℝ) (h : p < 1) :
    p ≤ -Real.log (1-p) ∧ -Real.log (1-p) ≤ p/(1-p) := by
  have hpos : 0 < 1-p := by linarith
  constructor
  · linarith [Real.log_le_sub_one_of_pos hpos]
  · have ht := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at ht
    apply le_trans ht
    apply le_of_eq
    field_simp

theorem joining_limit (a : ℕ → ℕ) (p : ℕ → ℝ) (t : ℝ)
    (hp : ∀ n, p n < 1) (ht : 0 ≤ t)
    (h0 : Tendsto p atTop (𝓝 0))
    (hlim : Tendsto (fun n => (a n : ℝ)*p n) atTop (𝓝 t)) :
    Tendsto (fun n => joining (a n) (p n)) atTop (𝓝 (multiplier t)) := by
  have h1 : Tendsto (fun n => 1-p n) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub h0
  have h2 : Tendsto (fun n => (a n : ℝ)*p n/(1-p n)) atTop (𝓝 t) := by
    simpa only [div_one] using hlim.div h1 (by norm_num)
  have h3 : Tendsto (fun n => (a n : ℝ) * -Real.log (1-p n)) atTop (𝓝 t) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlim h2
    · intro n
      exact mul_le_mul_of_nonneg_left (neglog_bounds _ (hp n)).1 (by positivity)
    · intro n
      dsimp only
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (neglog_bounds _ (hp n)).2 (by positivity)
  have h4 := h3.rexp.div (((tendsto_const_nhds (x := (1:ℝ))).add hlim).pow 2)
    (by positivity)
  apply h4.congr'
  filter_upwards with n
  change Real.exp ((a n : ℝ) * -Real.log (1-p n)) / (1+(a n : ℝ)*p n)^2 =
    joining (a n) (p n)
  have ht' : 0 < 1-p n := sub_pos.mpr (hp n)
  rw [mul_neg, Real.exp_neg, Real.exp_nat_mul, Real.exp_log ht']
  unfold joining
  simp only [div_eq_mul_inv, mul_inv_rev, one_mul, mul_comm]

end LongLineIsolation
