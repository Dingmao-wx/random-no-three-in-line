import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! One-step relative entropy against independent clocks, using
the ordered pair count for simultaneous events. -/
namespace Conditioning.Clocks
open Real Finset
noncomputable section
open scoped Classical

def loss (p q : ℝ) := (p-q)^2/q

theorem excess {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (h : q ≤ 1/2) :
    p * log p - (p * log q + (1-p)*log (1-q)) ≤
      p + loss p q + 2*q^2 := by
  have hq' : 0 < 1-q := by linarith
  have a := log_le_sub_one_of_pos (inv_pos.mpr hq')
  rw [log_inv] at a
  have hu : (1-q)⁻¹ - 1 ≤ q + 2*q^2 := by
    rw [sub_le_iff_le_add,inv_eq_one_div,div_le_iff₀ hq']
    nlinarith [mul_nonneg (sq_nonneg q) (show 0 ≤ 1-2*q by linarith)]
  have hb := mul_nonpos_of_nonneg_of_nonpos hp (log_nonpos hq'.le (by linarith))
  rcases hp.eq_or_lt with hh|hh
  · subst p
    simp only [zero_mul,sub_zero,one_mul,zero_add,loss,zero_sub,neg_sq,
      show q^2/q = q by field_simp; ring]
    linarith
  have l := log_le_sub_one_of_pos (div_pos hh hq)
  rw [log_div hh.ne' hq.ne'] at l
  have e : p*(p/q-1) = p-q+loss p q := by
    unfold loss
    field_simp
    ring
  linarith [mul_le_mul_of_nonneg_left l hp]


theorem lower_cost {p q : ℝ} (hq : 0 < q) : p ≤ 2*q + loss p q := by
  unfold loss
  rw [← sub_le_iff_le_add',le_div_iff₀ hq]
  nlinarith [sq_nonneg (p-3*q/2)]

variable {α : Type*} [Fintype α] [DecidableEq α]

def hit (P : Finset α → ℝ) (x : α) :=
  ∑ A, if x ∈ A then P A else 0

def pairs (A : Finset α) := (A.card : ℝ) * (A.card-1 : ℝ)

theorem aggregate (P : Finset α → ℝ) (f : α → ℝ) :
    ∑ A, P A * ∑ x ∈ A, f x = ∑ x, hit P x * f x := by
  simp only [hit,Finset.sum_mul,Finset.mul_sum,ite_mul,zero_mul]
  rw [sum_comm (s := (univ : Finset α))]
  apply sum_congr rfl
  intro A _
  rw [← sum_filter]
  simp

variable {P : Finset α → ℝ} {B : ℝ}

theorem entropy_atom (hp : ∀ A, 0 ≤ P A) (ht : ∑ A, P A = 1)
    (hB : 0 ≤ B) (hb : ∀ x, -B ≤ log (hit P x)) (A : Finset α) :
    P A * log (P A) ≤ P A * ((∑ x ∈ A, log (hit P x)) +
       B * pairs A + (1-P ∅) * ((A.card : ℝ)-1)) := by
  have hu (T : Finset α) : P T ≤ 1 := by
    rw [← ht]
    exact single_le_sum (fun i _ => hp i) (mem_univ _)
  rcases (hp A).eq_or_lt with ha|ha
  · rw [← ha, zero_mul, zero_mul]
  apply mul_le_mul_of_nonneg_left _ ha.le
  rcases Nat.eq_zero_or_pos A.card with h|h
  · rw [card_eq_zero.mp h] at ha ⊢
    simp [pairs]
    simpa using log_le_sub_one_of_pos ha
  by_cases h1 : A.card = 1
  · obtain ⟨x,rfl⟩ := card_eq_one.mp h1
    have hl : P {x} ≤ hit P x := by
      unfold hit
      have h := single_le_sum (f := fun T : Finset α => if x ∈ T then P T else 0)
        (fun T _ => by dsimp only; exact ite_nonneg (hp T) le_rfl) (mem_univ ({x} : Finset α))
      simpa using h
    simpa [pairs] using log_le_log ha hl
  have hc : (2:ℝ) ≤ A.card := by exact_mod_cast (show 2 ≤ A.card by omega)
  have hg := sum_le_sum (s := A) (fun x _ => hb x)
  rw [sum_const,nsmul_eq_mul] at hg
  unfold pairs
  nlinarith [log_nonpos ha.le (hu A),mul_nonneg hB
    (mul_nonneg (show (0:ℝ) ≤ A.card by positivity) (show 0 ≤ (A.card:ℝ)-2 by linarith)),
    mul_nonneg (sub_nonneg.mpr (hu ∅)) (show 0 ≤ (A.card:ℝ)-1 by linarith)]

theorem count_bounds (hp : ∀ A, 0 ≤ P A) (ht : ∑ A, P A = 1) :
    1 - P ∅ ≤ ∑ x, hit P x ∧
    (∑ x, hit P x) ≤ 1 - P ∅ + ∑ A, P A * pairs A := by
  have h := aggregate P (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  have e : 1 - P ∅ = ∑ A, P A * (if A = ∅ then (0:ℝ) else 1) := by
    simp only [mul_ite,mul_zero,mul_one,ite_eq_right_iff]
    have hh (A : Finset α) : (if A = ∅ then (0:ℝ) else P A) =
        P A - (if A = ∅ then P A else 0) := by split <;> simp
    simp only [hh,sum_sub_distrib,ht,sum_ite_eq',mem_univ,ite_true]
  rw [e,← h,← sum_add_distrib]
  constructor
  · apply sum_le_sum
    intro A _
    apply mul_le_mul_of_nonneg_left _ (hp A)
    split
    · positivity
    · rename_i ne
      exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr ne)
  · apply sum_le_sum
    intro A _
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hp A)
    split
    · subst A; simp [pairs]
    · unfold pairs; nlinarith [sq_nonneg ((A.card:ℝ)-1)]

def clockKL (P : Finset α → ℝ) (q : α → ℝ) :=
  (∑ A, P A * log (P A)) -
    ∑ x, (hit P x * log (q x) + (1-hit P x) * log (1-q x))

theorem clock_bound (hp : ∀ A, 0 ≤ P A) (ht : ∑ A, P A = 1)
    (hB : 0 ≤ B) (hb : ∀ x, -B ≤ log (hit P x))
    {q : α → ℝ} (hq : ∀ x, 0 < q x) (hu : ∀ x, q x ≤ 1/2) :
    clockKL P q ≤ 6*(∑ x, q x)^2 + 3*(∑ x, loss (hit P x) (q x)) +
       (1+B)*(∑ A, P A * pairs A) := by
  have hx (x : α) : 0 ≤ hit P x := sum_nonneg (fun A _ => ite_nonneg (hp A) le_rfl)
  have hn := sum_le_sum (s := univ) (fun x _ => excess (hx x) (hq x) (hu x))
  rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum] at hn
  have hm := sum_le_sum (s := univ) (fun x _ => lower_cost (p := hit P x) (hq x))
  rw [sum_add_distrib,← mul_sum] at hm
  have hs := sum_le_sum (s := univ) (fun A _ => entropy_atom hp ht hB hb A)
  have he := aggregate P (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at he
  simp_rw [mul_add, mul_left_comm (P _) B, mul_left_comm (P _) (1-P ∅),
    mul_sub (P _) (Nat.cast _), mul_one] at hs
  rw [sum_add_distrib,sum_add_distrib,aggregate,← mul_sum,← mul_sum,sum_sub_distrib,he,ht] at hs
  have hsq : ∑ x, q x ^ 2 ≤ (∑ x, q x)^2 := by
    rw [sq,Finset.sum_mul]
    exact sum_le_sum fun x _ => by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (single_le_sum (fun z _ => (hq z).le) (mem_univ _)) (hq x).le
  have hc := count_bounds hp ht
  have hz := hp ∅
  have hz' : P ∅ ≤ 1 := ht ▸ single_le_sum (fun z _ => hp z) (mem_univ _)
  have hl : 0 ≤ ∑ x, loss (hit P x) (q x) :=
    sum_nonneg fun x _ => div_nonneg (sq_nonneg _) (hq x).le
  have ha : (1-P ∅)*(∑ x, hit P x) ≤ 4*(∑ x, q x)^2 + 2*(∑ x, loss (hit P x) (q x)) := by
    nlinarith [mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hz'),
      mul_le_mul_of_nonneg_left hc.1 (sub_nonneg.mpr hz'),
      sq_nonneg (1-P ∅-2*(∑ x, q x))]
  rw [clockKL,sum_add_distrib]
  linarith [hc.2]

def independent (q : α → ℝ) (A : Finset α) :=
  ∏ x, if x ∈ A then q x else 1-q x

theorem product_log {q : α → ℝ} (hq : ∀ x, 0 < q x) (hu : ∀ x, q x ≤ 1/2)
    (ht : ∑ A, P A = 1) :
    ∑ A, P A * log (independent q A) =
      ∑ x, (hit P x * log (q x) + (1-hit P x)*log (1-q x)) := by
  have hn (A : Finset α) (x : α) : (if x ∈ A then q x else 1-q x) ≠ 0 := by
    split
    · exact (hq x).ne'
    · linarith [hu x]
  simp_rw [independent, log_prod _ _ (fun x _ => hn _ x), Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  have h (A : Finset α) : P A * log (if x ∈ A then q x else 1-q x) =
      (if x ∈ A then P A else 0)*log (q x) +
      (P A - (if x ∈ A then P A else 0))*log (1-q x) := by split <;> ring
  simp_rw [h]
  rw [sum_add_distrib,← sum_mul,← sum_mul,sum_sub_distrib,ht,hit]

theorem relative_entropy (hp : ∀ A, 0 ≤ P A) (ht : ∑ A, P A = 1)
    (hB : 0 ≤ B) (hb : ∀ x, 0 < hit P x → exp (-B) ≤ hit P x)
    {q : α → ℝ} (hq : ∀ x, 0 < q x) (hu : ∀ x, q x ≤ 1/2) :
    (∑ A, P A * log (P A / independent q A)) ≤
      6*(∑ x, q x)^2 + 3*(∑ x, loss (hit P x) (q x)) +
       (1+B)*(∑ A, P A * pairs A) := by
  have hl (x : α) : -B ≤ log (hit P x) := by
    have hx : 0 ≤ hit P x := sum_nonneg (fun A _ => ite_nonneg (hp A) le_rfl)
    rcases hx.eq_or_lt with h|h
    · rw [← h,log_zero]; linarith
    · simpa using log_le_log (exp_pos _) (hb x h)
  have e (A : Finset α) : P A * log (P A / independent q A) =
      P A * log (P A) - P A * log (independent q A) := by
    by_cases h : P A = 0
    · simp [h]
    have hn : 0 < independent q A := by
      unfold independent
      apply prod_pos
      intro x _
      split
      · exact hq x
      · linarith [hu x]
    rw [log_div h hn.ne',mul_sub]
  simp_rw [e]
  rw [sum_sub_distrib,product_log hq hu ht]
  exact clock_bound hp ht hB hl hq hu

theorem independent_sum (q : α → ℝ) : ∑ A, independent q A = 1 := by
  have h (A : Finset α) :
      independent q A = (∏ x ∈ A, q x) * ∏ x ∈ univ \ A, (1-q x) := by
    have he : univ.filter (fun i => i ∉ A) = univ \ A := by ext; simp
    rw [independent,prod_ite q (fun x => 1-q x),filter_mem_eq_inter,univ_inter,he]
  simp_rw [h]
  simpa using (prod_add q (fun i => 1-q i) univ).symm

variable {β : Type*} [Fintype β]

def step (D : β → Finset α) (A : Finset α) : ℝ :=
  ∑ z, if D z = A then (Fintype.card β : ℝ)⁻¹ else 0

theorem step_mean (D : β → Finset α) (f : Finset α → ℝ) :
    ∑ A, step D A * f A = (∑ z, f (D z)) / Fintype.card β := by
  simp only [step,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp [div_eq_inv_mul,mul_sum]

theorem step_hit (D : β → Finset α) (x : α) : hit (step D) x =
    ((univ.filter fun z => x ∈ D z).card : ℝ) / Fintype.card β := by
  have h := step_mean D (fun A => if x ∈ A then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero] at h
  rw [hit,h,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem uniform_step [Nonempty β] (D : β → Finset α)
    {q : α → ℝ} (hq : ∀ x, 0 < q x) (hu : ∀ x, q x ≤ 1/2) :
    (∑ A, step D A * log (step D A / independent q A)) ≤
      6*(∑ x, q x)^2 +
      3*(∑ x, loss (((univ.filter fun z => x ∈ D z).card : ℝ) / Fintype.card β) (q x)) +
      (1+log (Fintype.card β))*((∑ z, pairs (D z)) / Fintype.card β) := by
  have hn : (1:ℝ) ≤ Fintype.card β := by exact_mod_cast Fintype.card_pos
  have hp (A : Finset α) : 0 ≤ step D A := by
    unfold step
    apply sum_nonneg
    intro z _
    split <;> positivity
  have ht : ∑ A, step D A = 1 := by
    have h := step_mean D (fun _ => 1)
    simpa [show (Fintype.card β : ℝ) ≠ 0 by linarith] using h
  have hb (x : α) (h : 0 < hit (step D) x) :
      exp (-log (Fintype.card β)) ≤ hit (step D) x := by
    have hpos : 0 < (Fintype.card β : ℝ) := by linarith
    rw [step_hit] at h ⊢
    rw [exp_neg,exp_log hpos,inv_eq_one_div]
    apply div_le_div_of_nonneg_right _ hpos.le
    have hh := (div_pos_iff_of_pos_right hpos).mp h
    exact_mod_cast (show 1 ≤ (univ.filter fun z => x ∈ D z).card by exact_mod_cast hh)
  have h := relative_entropy hp ht (log_nonneg hn) hb hq hu
  simpa only [step_hit,step_mean] using h

end
end Conditioning.Clocks
