import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Finite calculations for the grid label problem. -/
open Finset
namespace Conditioning.GridLabels
noncomputable section

variable {V L : Type*} [Fintype V] [Fintype L]

def quad (A : V → V → ℝ) (x : V → ℝ) := ∑ i, ∑ j, A i j * (x i * x j)
def row (C : L → V → ℝ) (x : V → ℝ) (l : L) := ∑ i, C l i * x i
def gram (C : L → V → ℝ) (i j : V) := ∑ l, C l i * C l j

theorem gram_sq (C : L → V → ℝ) (x : V → ℝ) :
    quad (gram C) x = ∑ l, (row C x l)^2 := by
  unfold quad gram
  simp_rw [sum_mul]
  simp_rw [sum_comm (s := (univ : Finset V)) (t := (univ : Finset L))]
  apply sum_congr rfl
  intro l _
  unfold row
  rw [sq, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

theorem transpose (C : L → V → ℝ) (w : L → ℝ) (x : V → ℝ) :
    ∑ l, w l * row C x l = ∑ i, (∑ l, w l * C l i) * x i := by
  simp_rw [row,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

theorem diagonal_bound [DecidableEq V] {A : V → V → ℝ} {C : L → V → ℝ}
    {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) {D : ℝ}
    (hp : ∀ i j, gram C i j ≤ A i j + (if i = j then D else 0)) :
    ∑ l, (row C x l)^2 ≤ quad A x + D * ∑ i, (x i)^2 := by
  rw [← gram_sq]
  unfold quad
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  refine (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
    (hp i j) (mul_nonneg (hx i) (hx j))).trans_eq ?_
  simp_rw [add_mul, sum_add_distrib, ite_mul, zero_mul]
  simp [sq]

theorem weighted_cliques [DecidableEq V] {A : V → V → ℝ} {C : L → V → ℝ}
    {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) {D η b : ℝ} (hD : 0 ≤ D) (he : 0 ≤ η)
    (hu : ∀ i, x i ≤ b)
    (hp : ∀ i j, gram C i j ≤ A i j + (if i = j then D else 0))
    (w : L → ℝ) (hw : 0 < ∑ l, (w l)^2)
    (hc : ∀ i, 0 < x i → η ≤ ∑ l, w l * C l i) :
    (η * ∑ i, x i)^2 / (∑ l, (w l)^2) - D * b * (∑ i, x i) ≤ quad A x := by
  have ht : η * (∑ i, x i) ≤ ∑ l, w l * row C x l := by
    rw [transpose, mul_sum]
    apply sum_le_sum
    intro i _
    rcases (hx i).eq_or_lt with h | h
    · rw [← h,mul_zero,mul_zero]
    · exact mul_le_mul_of_nonneg_right (hc i h) h.le
  have hl := pow_le_pow_left₀ (mul_nonneg he (sum_nonneg fun i _ => hx i)) ht 2
  have hm := hl.trans (sum_mul_sq_le_sq_mul_sq univ w (row C x))
  have hd := diagonal_bound hx hp
  have hb : ∑ i, x i ^ 2 ≤ b * ∑ i, x i := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => by rw [sq]; exact mul_le_mul_of_nonneg_right (hu i) (hx i)
  rw [sub_le_iff_le_add, div_le_iff₀ hw, mul_comm _ (∑ l, (w l)^2), mul_assoc D]
  exact hm.trans (mul_le_mul_of_nonneg_left
    (hd.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb hD))) hw.le)

def inner (C : L → V → ℝ) (x y : V → ℝ) := ∑ l, row C x l * row C y l

theorem gram_cs (C : L → V → ℝ) (x y : V → ℝ) :
    (inner C x y)^2 ≤ quad (gram C) x * quad (gram C) y := by
  rw [gram_sq,gram_sq]
  exact sum_mul_sq_le_sq_mul_sq univ (row C x) (row C y)

theorem gram_tangent (C : L → V → ℝ) (x y : V → ℝ) :
    2 * inner C x y - quad (gram C) y ≤ quad (gram C) x := by
  rw [gram_sq,gram_sq]
  unfold inner
  rw [mul_sum,← sum_sub_distrib]
  apply sum_le_sum
  intro l _
  nlinarith [sq_nonneg (row C x l - row C y l)]

section Sets
variable [DecidableEq V]

def incidence (H : L → Finset V) (l : L) (i : V) : ℝ := if i ∈ H l then 1 else 0

omit [Fintype V] in
theorem codegree (H : L → Finset V) (i j : V) :
    gram (incidence H) i j = ((univ.filter fun l => i ∈ H l ∧ j ∈ H l).card : ℝ) := by
  rw [← sum_boole]
  unfold gram incidence
  apply sum_congr rfl
  intro l _
  by_cases h : i ∈ H l <;> simp [h]

/-- Ordered weighted edge count with an edge-disjoint family of cliques.
The hypothesis on distinct pairs is the exact incidence condition. -/
theorem clique_test (H : L → Finset V) (A : V → V → ℝ)
    (ha : ∀ i, A i i = 0)
    (hp : ∀ i j, i ≠ j →
      ((univ.filter fun l => i ∈ H l ∧ j ∈ H l).card : ℝ) ≤ A i j)
    {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) {D η b : ℝ} (hD : 0 ≤ D) (he : 0 ≤ η)
    (hu : ∀ i, x i ≤ b) (hd : ∀ i, ((univ.filter fun l => i ∈ H l).card : ℝ) ≤ D)
    (w : L → ℝ) (hw : 0 < ∑ l, (w l)^2)
    (hc : ∀ i, 0 < x i → η ≤ ∑ l ∈ univ.filter (fun l => i ∈ H l), w l) :
    (η * ∑ i, x i)^2 / (∑ l, (w l)^2) - D * b * (∑ i, x i) ≤ quad A x := by
  apply weighted_cliques (C := incidence H) hx hD he hu _ w hw
  · intro i hi
    simpa only [sum_filter, incidence, mul_ite, mul_one, mul_zero] using hc i hi
  · intro i j
    rw [codegree]
    by_cases h : i = j
    · subst j
      simpa [ha] using hd i
    · simpa [h] using hp i j h
end Sets

section Flags
variable [DecidableEq V]

def bit (h : ℝ) (b : Bool) : ℝ := if b then h else 1-h
def accept (P N : Finset V) (i : V) (b : Bool) : ℝ :=
  if b then (if i ∈ N then 0 else 1) else (if i ∈ P then 0 else 1)

omit [Fintype V] in
theorem flags_site (h : ℝ) (P N : Finset V) (i : V) :
    ∑ b, bit h b * accept P N i b =
      (if i ∈ P then h else 1) * (if i ∈ N then 1-h else 1) *
        (if i ∈ P ∩ N then 0 else 1) := by
  by_cases hi : i ∈ P <;> by_cases hj : i ∈ N <;> simp [Fintype.sum_bool,bit,accept,hi,hj]

theorem mask_prod (v : ℝ) (S : Finset V) :
    ∏ i, (if i ∈ S then v else 1) = v^S.card := by
  rw [← prod_filter]
  simp

theorem flag_probability (h : ℝ) (P N : Finset V) :
    ∑ f : V → Bool, (∏ i, bit h (f i)) * (∏ i, accept P N i (f i)) =
      if Disjoint P N then h ^ P.card * (1-h) ^ N.card else 0 := by
  have he := Fintype.prod_sum (κ := fun _ : V => Bool)
    (fun i b => bit h b * accept P N i b)
  simp_rw [flags_site, prod_mul_distrib, mask_prod] at he
  rw [← he]
  by_cases hd : Disjoint P N
  · simp [hd, disjoint_iff_inter_eq_empty.mp hd]
  · have hz : (P ∩ N).card ≠ 0 := by simpa [disjoint_iff_inter_eq_empty] using hd
    simp [hd, zero_pow hz]

def odds (a h : ℝ) (U : Finset V) (D : V → Finset V) (i : V) :=
  a * (if i ∈ U then h⁻¹ else 1) * ((1-h)⁻¹)^(D i).card

omit [Fintype V] in
theorem odds_prod (a h : ℝ) (U X : Finset V) (D : V → Finset V) :
    ∏ i ∈ X, odds a h U D i =
      a^X.card * (h⁻¹)^(X ∩ U).card * ((1-h)⁻¹)^(∑ i ∈ X, (D i).card) := by
  simp only [odds, prod_mul_distrib, prod_const, ← prod_filter, ← prod_pow_eq_pow_sum]
  have he : X.filter (fun i => i ∈ U) = X ∩ U := by ext; simp
  rw [he]

theorem cancel_surplus {a : ℝ} (ha : a ≠ 0) {m n : ℕ} (hm : m ≤ n) :
    a^m * (a⁻¹)^n = (a⁻¹)^(n-m) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ ha, one_pow, one_mul,
    Nat.add_sub_cancel_left]

/-- Equation (2.3) before normalisation. P is the set forced on and
the union of the D i is the set forced off. -/
theorem permission (a : ℝ) {h : ℝ} (hh : 0 < h) (hu : h < 1)
    (U X : Finset V) (D : V → Finset V) :
    (∑ f : V → Bool, (∏ i, bit h (f i)) *
      (∏ i, accept (X ∩ U) (X.biUnion D) i (f i)) * ∏ i ∈ X, odds a h U D i) =
      if Disjoint (X ∩ U) (X.biUnion D) then
        a^X.card * ((1-h)⁻¹)^((∑ i ∈ X, (D i).card) - (X.biUnion D).card) else 0 := by
  rw [← sum_mul, flag_probability, odds_prod]
  split
  · have hn : (X.biUnion D).card ≤ ∑ i ∈ X, (D i).card := card_biUnion_le
    rw [← cancel_surplus (sub_pos.mpr hu).ne' hn]
    have hc : h^(X ∩ U).card * (h⁻¹)^(X ∩ U).card = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hh.ne', one_pow]
    conv_rhs => lhs; rw [← one_mul (a^X.card), ← hc]
    ring
  · rw [zero_mul]

omit [Fintype V] in
theorem enabled_iff (U X : Finset V) (N : V → Finset V)
    (hs : ∀ i j, i ∈ N j → j ∈ N i) :
    Disjoint (X ∩ U) (X.biUnion fun i => N i ∩ U) ↔
      ∀ i ∈ X, ∀ j ∈ X, j ∈ N i → i ∉ U ∧ j ∉ U := by
  rw [disjoint_left]
  constructor
  · intro h i hi j hj hij
    exact ⟨fun hu => h (mem_inter.mpr ⟨hi,hu⟩)
        (mem_biUnion.mpr ⟨j,hj,mem_inter.mpr ⟨hs j i hij,hu⟩⟩),
      fun hu => h (mem_inter.mpr ⟨hj,hu⟩)
        (mem_biUnion.mpr ⟨i,hi,mem_inter.mpr ⟨hij,hu⟩⟩)⟩
  · intro h j hj hm
    obtain ⟨i,hi,he⟩ := mem_biUnion.mp hm
    exact (h i hi j (mem_inter.mp hj).1 (mem_inter.mp he).1).2 (mem_inter.mp hj).2

omit [Fintype V] in
theorem repeated_neighbours (X : Finset V) (D : V → Finset V) :
    2 * ((∑ i ∈ X, (D i).card) - (X.biUnion D).card) ≤
      ∑ z ∈ X.biUnion D, (X.filter fun i => z ∈ D i).card *
        ((X.filter fun i => z ∈ D i).card - 1) := by
  have h : ∑ i ∈ X, (D i).card =
      ∑ z ∈ X.biUnion D, (X.filter fun i => z ∈ D i).card := by
    have count (s : Finset V) (p : V → Prop) [DecidablePred p] :
        (s.filter p).card = ∑ i ∈ s, if p i then (1:ℕ) else 0 := by
      rw [← sum_filter]; simp
    simp_rw [count]
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    have hf : (X.biUnion D).filter (fun z => z ∈ D i) = D i := by
      ext z
      rw [mem_filter]
      exact and_iff_right_of_imp fun hz => mem_biUnion.mpr ⟨i,hi,hz⟩
    rw [← count,hf]
  rw [h]
  let m := fun z => (X.filter fun i => z ∈ D i).card
  have he : ∑ z ∈ X.biUnion D, m z ≤
      ∑ z ∈ X.biUnion D, (m z - 1) + (X.biUnion D).card := by
    rw [show (X.biUnion D).card = ∑ _z ∈ X.biUnion D, 1 by simp, ← sum_add_distrib]
    exact sum_le_sum fun z _ => by omega
  refine (Nat.mul_le_mul_left 2 (Nat.sub_le_iff_le_add.mpr he)).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro z _
  change 2 * (m z - 1) ≤ m z * (m z - 1)
  by_cases h2 : 2 ≤ m z
  · exact Nat.mul_le_mul_right _ h2
  · rw [show m z - 1 = 0 by omega, mul_zero, mul_zero]

end Flags

end
end Conditioning.GridLabels
