import Truncation
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Positivity

/-! Finite Bonferroni inversion for arbitrary nonnegative weights. -/
namespace Conditioning.Factorial
open Finset Real Filter Topology
noncomputable section

def term (F : ℕ → ℝ) (k i : ℕ) :=
  F (k+i) / ((k.factorial:ℝ) * i.factorial)

def partialMass (F : ℕ → ℝ) (k m : ℕ) :=
  ∑ i ∈ range (m+1), (-1:ℝ)^i * term F k i

def falling (l i : ℕ) : ℝ := l.descFactorial i

theorem term_falling (l k i : ℕ) :
    term (falling l) k i = (l.choose k:ℝ) * (l-k).choose i := by
  rw [term,falling,← Nat.descFactorial_mul_descFactorial (Nat.le_add_right k i),
    Nat.add_sub_cancel_left,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  have hk : (k.factorial:ℝ) ≠ 0 := by positivity
  have hi : (i.factorial:ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem alternating (l m : ℕ) :
    (∑ i ∈ range (m+1), (-1:ℝ)^i * ((l+1).choose i:ℝ)) =
      (-1:ℝ)^m * (l.choose m:ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,ih,Nat.choose_succ_succ,pow_succ]
    push_cast
    ring

theorem point_sieve (l k m : ℕ) :
    |(if l = k then (1:ℝ) else 0) - partialMass (falling l) k m| ≤
      term (falling l) k (m+1) := by
  simp only [partialMass,term_falling,mul_left_comm ((-1:ℝ)^_),← mul_sum]
  rcases lt_trichotomy l k with h|h|h
  · simp [h.ne,Nat.choose_eq_zero_of_lt h]
  · subst l
    have he (i : ℕ) : ((0:ℕ).choose i:ℝ) = if i = 0 then 1 else 0 := by
      cases i <;> simp
    simp [he]
  · rw [if_neg h.ne']
    obtain ⟨r,hr⟩ : ∃ r, l-k = r+1 := ⟨l-k-1,by omega⟩
    rw [hr,alternating,zero_sub,abs_neg,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,
      one_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (Nat.cast_nonneg _),
      Nat.choose_succ_succ,Nat.cast_add]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

variable {α : Type*}

def moment (S : Finset α) (w : α → ℝ) (X : α → ℕ) (i : ℕ) :=
  ∑ s ∈ S, falling (X s) i * w s

def mass (S : Finset α) (w : α → ℝ) (X : α → ℕ) (k : ℕ) :=
  ∑ s ∈ S.filter (fun s => X s = k), w s

theorem term_sum (S : Finset α) (w : α → ℝ) (X : α → ℕ) (k i : ℕ) :
    term (moment S w X) k i = ∑ s ∈ S, term (falling (X s)) k i * w s := by
  rw [term,moment,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro s _
  unfold term
  ring

theorem weighted_sieve (S : Finset α) (w : α → ℝ) (X : α → ℕ)
    (hw : ∀ s ∈ S, 0 ≤ w s) (k m : ℕ) :
    |mass S w X k - partialMass (moment S w X) k m| ≤ term (moment S w X) k (m+1) := by
  simp only [mass,sum_filter,partialMass,term_sum,mul_sum]
  rw [sum_comm (s := range (m+1)),← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s hs => ?_)
  have h := mul_le_mul_of_nonneg_right (point_sieve (X s) k m) (hw s hs)
  rw [← abs_of_nonneg (hw s hs)] at h
  rw [← abs_mul,abs_of_nonneg (hw s hs),sub_mul,ite_mul,one_mul,zero_mul,partialMass,sum_mul] at h
  simpa only [mul_assoc] using h

theorem series_limit (μ : ℝ) (k : ℕ) :
    Tendsto (fun m => partialMass (fun j => μ^j) k m) atTop (𝓝 (poissonMass μ k)) := by
  have h := NormedSpace.expSeries_div_hasSum_exp ℝ (-μ)
  rw [← Real.exp_eq_exp_ℝ] at h
  have ht := (h.mul_right (μ^k / (k.factorial:ℝ))).tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)
  apply ht.congr'
  refine Eventually.of_forall fun m => sum_congr rfl ?_
  intro i _
  rw [term,pow_add,neg_eq_neg_one_mul μ,mul_pow]
  ring

theorem remainder_limit (μ : ℝ) (k : ℕ) :
    Tendsto (fun m => term (fun j => μ^j) k (m+1)) atTop (𝓝 0) := by
  have ht := ((NormedSpace.expSeries_div_hasSum_exp ℝ μ).summable.tendsto_atTop_zero.mul_const
    (μ^k / (k.factorial:ℝ))).comp (tendsto_add_atTop_nat 1)
  rw [zero_mul] at ht
  apply ht.congr'
  refine Eventually.of_forall fun m => ?_
  simp only [Function.comp_apply,term,pow_add]
  ring

theorem sieve_limit {F : ℕ → ℕ → ℝ} {P : ℕ → ℝ} {μ : ℝ} (k : ℕ)
    (hs : ∀ᶠ n in atTop, ∀ m, |P n - partialMass (F n) k m| ≤ term (F n) k (m+1))
    (hm : ∀ i, Tendsto (fun n => F n i) atTop (𝓝 (μ^i))) :
    Tendsto P atTop (𝓝 (poissonMass μ k)) := by
  have ht (i : ℕ) : Tendsto (fun n => term (F n) k i) atTop
      (𝓝 (term (fun j => μ^j) k i)) :=
    (hm (k+i)).div_const _
  have ha (m : ℕ) : Tendsto (fun n => partialMass (F n) k m) atTop
      (𝓝 (partialMass (fun j => μ^j) k m)) :=
    tendsto_finset_sum _ (fun i _ => (ht i).const_mul _)
  rw [Metric.tendsto_nhds]
  intro ε he
  have hp : 0 < ε/4 := by positivity
  obtain ⟨m,h₁,h₂⟩ := ((Metric.tendsto_nhds.mp (series_limit μ k) _ hp).and
    ((remainder_limit μ k).eventually_lt_const hp)).exists
  filter_upwards [hs,Metric.tendsto_nhds.mp (ha m) _ hp,
    (ht (m+1)).eventually_lt_const (show term (fun j => μ^j) k (m+1) < ε/2 by linarith)]
    with n hn h₃ h₄
  rw [Real.dist_eq] at h₁ h₃ ⊢
  refine lt_of_le_of_lt (abs_sub_le _ (partialMass (F n) k m) _) ?_
  linarith only [hn m,h₄,h₃,h₁,abs_sub_le (partialMass (F n) k m)
    (partialMass (fun j => μ^j) k m) (poissonMass μ k)]

end
end Conditioning.Factorial
