import RandomGrid.BinaryGap
import RandomGrid.Models

/-! Non-identical product measures on a finite ground set. -/
namespace RandomGrid.Coupling
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V]

def push (i : V) (a : Bool) (R : Finset V) : Finset V := if a then insert i R else R

def weight (p : V → ℝ) (S R : Finset V) : ℝ :=
  (∏ i ∈ R, p i) * ∏ i ∈ S \ R, (1 - p i)

theorem weight_const (p : ℝ) (S R : Finset V) :
    weight (fun _ => p) S R = bern S p R := by simp [weight, bern]

theorem weight_sum (p : V → ℝ) (S : Finset V) :
    ∑ R ∈ S.powerset, weight p S R = 1 := by
  simpa [weight] using (prod_add p (fun i => 1-p i) S).symm

def integral (p : V → ℝ) (S : Finset V) (A : Finset V → Prop) (f : Finset V → ℝ) : ℝ :=
  by classical exact ∑ R ∈ S.powerset, if A R then weight p S R * f R else 0

def mass (p : V → ℝ) (S : Finset V) (A : Finset V → Prop) :=
  integral p S A (fun _ => 1)

def cond (p : V → ℝ) (S : Finset V) (A : Finset V → Prop) (f : Finset V → ℝ) :=
  integral p S A f / mass p S A

theorem weight_nn {p : V → ℝ} {S R : Finset V} (hp : ∀ i ∈ S, p i ∈ Set.Icc (0:ℝ) 1)
    (hR : R ⊆ S) : 0 ≤ weight p S R := by
  apply mul_nonneg
  · exact prod_nonneg fun i hi => (hp i (hR hi)).1
  · exact prod_nonneg fun i hi => sub_nonneg.mpr (hp i (mem_sdiff.mp hi).1).2

theorem mass_nn {p : V → ℝ} {S : Finset V} (hp : ∀ i ∈ S, p i ∈ Set.Icc (0:ℝ) 1)
    (A : Finset V → Prop) : 0 ≤ mass p S A := by
  unfold mass integral
  apply sum_nonneg
  intro R h
  split
  · exact mul_nonneg (weight_nn hp (mem_powerset.mp h)) zero_le_one
  · exact le_rfl

theorem integral_null {p : V → ℝ} {S : Finset V} (hp : ∀ i ∈ S, p i ∈ Set.Icc (0:ℝ) 1)
    {A : Finset V → Prop} (h : mass p S A = 0) (f : Finset V → ℝ) :
    integral p S A f = 0 := by
  classical
  unfold mass integral at h
  have h0 : ∀ R ∈ S.powerset, 0 ≤ (if A R then weight p S R * 1 else 0) := by
    intro R hR
    split
    · exact mul_nonneg (weight_nn hp (mem_powerset.mp hR)) zero_le_one
    · exact le_rfl
  have hz := (sum_eq_zero_iff_of_nonneg h0).mp h
  unfold integral
  apply sum_eq_zero
  intro R hR
  by_cases ha : A R
  · have he := hz R hR
    simp [ha] at he
    simp [ha, he]
  · simp [ha]

theorem mass_cond {p : V → ℝ} {S : Finset V} (hp : ∀ i ∈ S, p i ∈ Set.Icc (0:ℝ) 1)
    (A : Finset V → Prop) (f : Finset V → ℝ) :
    mass p S A * cond p S A f = integral p S A f := by
  unfold cond
  by_cases h : mass p S A = 0
  · rw [integral_null hp h, zero_div, mul_zero]
  · exact mul_div_cancel₀ _ h

theorem weight_insert {S R : Finset V} {i : V} (hi : i ∉ S) (hR : R ⊆ S)
    (p : V → ℝ) (a : Bool) :
    weight p (insert i S) (push i a R) = bit (p i) a * weight p S R := by
  have hiR : i ∉ R := fun h => hi (hR h)
  have hd : i ∉ S \ R := fun h => hi (mem_sdiff.mp h).1
  cases a
  · have he : insert i S \ R = insert i (S \ R) := by
      ext x
      by_cases h : x = i
      · subst x; simp [hiR]
      · simp [h]
    simp only [weight, push, if_false, Bool.false_eq_true, he, prod_insert hd, bit_false]
    ring
  · have he : insert i S \ insert i R = S \ R := by
      ext x
      by_cases h : x = i
      · subst x; simp [hi]
      · simp [h]
    simp [weight, push, he, prod_insert hiR, mul_assoc]

theorem integral_step {i : V} {S : Finset V} (hi : i ∉ S)
    (p : V → ℝ) (A : Finset V → Prop) (f : Finset V → ℝ) :
    integral p (insert i S) A f =
      ∑ a : Bool, bit (p i) a * integral p S (A ∘ push i a) (f ∘ push i a) := by
  classical
  let g := fun R => if A R then weight p (insert i S) R * f R else 0
  have hd : Disjoint S.powerset (S.powerset.image (insert i)) := by
    rw [disjoint_left]
    intro R hR he
    obtain ⟨T, _, rfl⟩ := mem_image.mp he
    exact hi (mem_powerset.mp hR (mem_insert_self _ _))
  have hinj : ∀ R ∈ S.powerset, ∀ T ∈ S.powerset, insert i R = insert i T → R = T := by
    intro R hr T ht h
    have h₁ : i ∉ R := fun e => hi (mem_powerset.mp hr e)
    have h₂ : i ∉ T := fun e => hi (mem_powerset.mp ht e)
    simpa [h₁, h₂] using congrArg (fun U : Finset V => U.erase i) h
  have branch (a : Bool) :
      (∑ R ∈ S.powerset, g (push i a R)) =
        bit (p i) a * integral p S (A ∘ push i a) (f ∘ push i a) := by
    unfold integral
    rw [mul_sum]
    apply sum_congr rfl
    intro R hr
    simp only [g, Function.comp_apply, weight_insert hi (mem_powerset.mp hr) p a,
      mul_ite, mul_zero, mul_assoc]
  change (∑ R ∈ (insert i S).powerset, g R) = _
  rw [powerset_insert, sum_union hd, sum_image hinj, Fintype.sum_bool, ← branch, ← branch, add_comm]
  rfl

def child (p : V → ℝ) (S : Finset V) (i : V) (A : Finset V → Prop) (a : Bool) :=
  mass p S (A ∘ push i a)

theorem split_insert {i : V} {S : Finset V} (hi : i ∉ S) {p : V → ℝ}
    (hp : ∀ j ∈ insert i S, p j ∈ Set.Icc (0:ℝ) 1)
    {A : Finset V → Prop} (ha : 0 < mass p (insert i S) A) :
    Split (p i) (child p S i A) (mass p (insert i S) A) :=
  ⟨hp i (mem_insert_self _ _), fun _ => mass_nn (fun j hj => hp j (mem_insert_of_mem hj)) _,
    (integral_step hi p A (fun _ => 1)).symm, ha⟩

theorem cond_insert {i : V} {S : Finset V} (hi : i ∉ S) {p : V → ℝ}
    (hp : ∀ j ∈ S, p j ∈ Set.Icc (0:ℝ) 1) (A : Finset V → Prop) (f : Finset V → ℝ) :
    cond p (insert i S) A f =
    ∑ a : Bool, posterior (p i) (child p S i A) (mass p (insert i S) A) a *
      cond p S (A ∘ push i a) (f ∘ push i a) := by
  unfold cond
  rw [integral_step hi p A f]
  simp only [div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro a _
  change _ = (bit (p i) a * mass p S (A ∘ push i a) / mass p (insert i S) A) *
    (integral p S (A ∘ push i a) (f ∘ push i a) * (mass p S (A ∘ push i a))⁻¹)
  have h := mass_cond hp (A ∘ push i a) (f ∘ push i a)
  unfold cond at h
  rw [div_eq_mul_inv] at h
  rw [div_eq_mul_inv]
  linear_combination -(bit (p i) a * (mass p (insert i S) A)⁻¹) * h

end
end RandomGrid.Coupling
