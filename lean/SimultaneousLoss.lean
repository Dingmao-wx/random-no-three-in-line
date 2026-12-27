import ProductReveal
import Mathlib.Tactic.Positivity

/-! Finite moment tests for simultaneous losses, Lemma 14.2.
P and Q may be on different spaces, with different hidden variables.
The distance premise only uses the gap of an observable event. -/
namespace Conditioning.Loss
open Conditioning.Reveal Finset
noncomputable section
variable {α β : Type*} [Fintype α] [Fintype β]

def avg (P : Law α) (f : α → ℝ) : ℝ := ∑ x, P.mass x * f x

def prob (P : Law α) (E : α → Prop) : ℝ := by
  classical
  exact avg P fun x => if E x then 1 else 0

theorem cut_upper (P : Law α) (X : α → ℝ) (hX : ∀ x, 0 ≤ X x)
    (u : ℝ) :
    u * prob P (fun x => u / 2 ≤ X x) ≤ 2 * avg P X := by
  classical
  unfold prob avg
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun x _ => ?_
  dsimp only
  split_ifs with h
  · rw [mul_one, mul_comm u, mul_left_comm 2]
    exact mul_le_mul_of_nonneg_left (by linarith) (P.pos x)
  · simp only [mul_zero]
    exact mul_nonneg (by norm_num) (mul_nonneg (P.pos x) (hX x))

theorem cut_lower (P : Law α) (X : α → ℝ) (u : ℝ)
    (hu : 0 < u) (hv : avg P (fun x => (X x - u)^2) ≤ u) :
    u * (1 - prob P (fun x => u / 2 ≤ X x)) ≤ 4 := by
  classical
  have core : u^2 * (1 - prob P (fun x => u / 2 ≤ X x)) ≤
      4 * avg P (fun x => (X x - u)^2) := by
    unfold prob avg
    conv_lhs => rhs; lhs; rw [← P.total]
    rw [← sum_sub_distrib, mul_sum, mul_sum]
    refine sum_le_sum fun x _ => ?_
    dsimp only
    split_ifs with h
    · rw [mul_one, sub_self, mul_zero]
      exact mul_nonneg (by norm_num) (mul_nonneg (P.pos x) (sq_nonneg _))
    · rw [mul_zero, sub_zero, mul_comm (u^2), mul_left_comm 4]
      exact mul_le_mul_of_nonneg_left
        (by nlinarith [mul_nonneg (show 0 ≤ u - 2*X x by linarith) (show 0 ≤ 3*u - 2*X x by linarith)]) (P.pos x)
  apply le_of_mul_le_mul_left _ hu
  rw [← mul_assoc, ← sq]
  exact core.trans (by linarith)

theorem heavy (P : Law α) (Q : Law β) (X : α → ℝ) (Y : β → ℝ)
    {u j h a H d : ℝ} (ha : 0 < a) (hH : 0 < H) (hj : H ≤ 2*j)
    (hh : 0 ≤ h) (hu : j*a ≤ u) (hX : ∀ x, 0 ≤ X x)
    (hm : avg P X ≤ j*h) (hv : avg Q (fun y => (Y y - u)^2) ≤ u)
    (hd : prob Q (fun y => u/2 ≤ Y y) - prob P (fun x => u/2 ≤ X x) ≤ d) :
    1 - 2*h/a - 8/(H*a) ≤ d := by
  have hj0 : 0 < j := by linarith
  have hu0 := lt_of_lt_of_le (mul_pos hj0 ha) hu
  have hp : prob P (fun x => u/2 ≤ X x) ≤ 2*h/a := by
    have hh' : j*a * (2*h/a) = 2*(j*h) := by
      rw [mul_assoc, mul_div_cancel₀ _ ha.ne']
      ring
    apply le_of_mul_le_mul_left _ hu0
    exact (cut_upper P X hX u).trans (calc
      _ ≤ 2*(j*h) := by linarith
      _ = _ := hh'.symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hu (by positivity))
  have hq : 1 - prob Q (fun y => u/2 ≤ Y y) ≤ 8/(H*a) := by
    apply le_of_mul_le_mul_left _ hu0
    refine (cut_lower Q Y u hu0 hv).trans ?_
    rw [← mul_div_assoc, le_div_iff₀ (mul_pos hH ha)]
    nlinarith [mul_le_mul_of_nonneg_right hj ha.le]
  linarith

theorem hit (P : Law α) (Z : α → ℝ) (E : α → Prop)
    {w v : ℝ} (hw : 0 ≤ w) (hv : 0 ≤ v)
    (hs : ∀ x, ¬ E x → Z x = 0)
    (hm : w*v ≤ avg P Z) (h2 : avg P (fun x => (Z x)^2) ≤ v + v^2) :
    w^2 * v / (1+v) ≤ prob P E := by
  classical
  let c := w * (1+v)
  have hc : 0 ≤ c := by unfold c; positivity
  have core : 2*c * avg P Z ≤ w^2 * avg P (fun x => (Z x)^2) + (1+v)^2 * prob P E := by
    unfold prob avg
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    by_cases h : E x
    · simp only [if_pos h, mul_one]
      unfold c
      nlinarith only [mul_nonneg (P.pos x) (sq_nonneg (w*Z x - (1+v)))]
    · simp [h, hs x h]
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 1+v)).mpr
  apply le_of_mul_le_mul_right _ (show 0 < 1+v by positivity)
  have hmul := mul_le_mul_of_nonneg_left hm (show 0 ≤ 2*c by positivity)
  have hmul2 := mul_le_mul_of_nonneg_left h2 (sq_nonneg w)
  -- Rescale the square by w: the useful tangent has slope 2*w*(1+v).
  unfold c at core hmul
  nlinarith only [core, hmul, hmul2]

/-- Light ranks. The true witness count Z can be hidden. Its
positive values must force the observable event E. -/
theorem light (P : Law α) (Q : Law β) (Z : α → ℝ) (E : α → Prop) (G : β → Prop)
    {v e l a H d : ℝ} (he : e ≤ 1) (hl : 0 ≤ l) (hv : l ≤ 2*v)
    (hs : ∀ x, ¬ E x → Z x = 0)
    (hm : (1-e)*v ≤ avg P Z) (h2 : avg P (fun x => (Z x)^2) ≤ v + v^2)
    (hg : prob Q G ≤ H*a^2/2) (hd : prob P E - prob Q G ≤ d) :
    (1-e)^2*l/(2+l) - H*a^2/2 ≤ d := by
  have hv0 : 0 ≤ v := by linarith
  have core := hit P Z E (sub_nonneg.mpr he) hv0 hs hm h2
  have h : (1-e)^2*l/(2+l) ≤ (1-e)^2*v/(1+v) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hv (sq_nonneg (1-e))]
  linarith

/-- The two alternatives use moments on the chosen ranks. No
independence is required once these hypotheses are supplied. -/
theorem separation (P : Law α) (Q : Law β) {h a H e l d : ℝ}
    (ha : 0 < a) (hH : 0 < H) (hh : 0 ≤ h) (he : e ≤ 1) (hl : 0 ≤ l)
    (cases' :
      (∃ (X : α → ℝ) (Y : β → ℝ) (j u : ℝ),
        H ≤ 2*j ∧ j*a ≤ u ∧ (∀ x, 0 ≤ X x) ∧ avg P X ≤ j*h ∧
        avg Q (fun y => (Y y - u)^2) ≤ u ∧
        prob Q (fun y => u/2 ≤ Y y) - prob P (fun x => u/2 ≤ X x) ≤ d) ∨
      (∃ (Z : α → ℝ) (E : α → Prop) (G : β → Prop) (v : ℝ),
        l ≤ 2*v ∧ (∀ x, ¬ E x → Z x = 0) ∧ (1-e)*v ≤ avg P Z ∧
        avg P (fun x => (Z x)^2) ≤ v + v^2 ∧ prob Q G ≤ H*a^2/2 ∧
        prob P E - prob Q G ≤ d)) :
    min (1 - 2*h/a - 8/(H*a)) ((1-e)^2*l/(2+l) - H*a^2/2) ≤ d := by
  rcases cases' with ⟨X,Y,j,u,hj,hu,hX,hm,hv,hd⟩ | ⟨Z,E,G,v,hv,hs,hm,h2,hg,hd⟩
  · exact (min_le_left _ _).trans (heavy P Q X Y ha hH hj hh hu hX hm hv hd)
  · exact (min_le_right _ _).trans (light P Q Z E G he hl hv hs hm h2 hg hd)

end
end Conditioning.Loss
