import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Deterministic comparisons for the observed pair score. Here x is the
normalized observed overlap and a the normalized host codegree. -/
namespace Conditioning.PairScore
open Finset
noncomputable section

/-! For common neighbours z, u z and v z are the partners in the two
links. A link is a matching, so each partner map is injective on its
domain. The formula below keeps the shared triple separate. -/
section Witnesses
variable {V : Type*} [DecidableEq V] (B S : Finset V) (u v : V → V)

theorem witness_degree
    (hu : Set.InjOn u ↑B) (hv : Set.InjOn v ↑B) (w : V) :
    (B.filter fun z => u z = w ∨ v z = w).card ≤ 2 := by
  let U := B.filter fun z => u z = w
  let W := B.filter fun z => v z = w
  have hU : U.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha, ea⟩ := mem_filter.mp ha
    obtain ⟨hb, eb⟩ := mem_filter.mp hb
    exact hu ha hb (ea.trans eb.symm)
  have hW : W.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha, ea⟩ := mem_filter.mp ha
    obtain ⟨hb, eb⟩ := mem_filter.mp hb
    exact hv ha hb (ea.trans eb.symm)
  have he : (B.filter fun z => u z = w ∨ v z = w) = U ∪ W := by
    ext z
    simp [U, W, and_or_left]
  rw [he]
  exact (card_union_le U W).trans (Nat.add_le_add hU hW)

theorem common_count (x y : V) (hx : x ∈ S) (hy : y ∈ S)
    (isolated : ∀ z ∈ B, z ∈ S → u z ∉ S) :
    (B.filter fun z => z ∉ S ∧ u z ∈ S ∧ v z ∈ S).card =
    (B.filter fun z => u z = y ∧ v z = x).card +
      ((B.filter fun z => ¬ (u z = y ∧ v z = x)).filter
        fun z => u z ∈ S ∧ v z ∈ S).card := by
  let D := B.filter fun z => z ∉ S ∧ u z ∈ S ∧ v z ∈ S
  let P := fun z => u z = y ∧ v z = x
  have h1 : D.filter P = B.filter P := by
    ext z
    simp only [D, mem_filter]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · rintro ⟨hz, hp⟩
      have a : u z ∈ S := hp.1.symm ▸ hy
      have b : v z ∈ S := hp.2.symm ▸ hx
      exact ⟨⟨hz, fun h => isolated z hz h a, a, b⟩, hp⟩
  have h2 : (D.filter fun z => ¬ P z) =
      ((B.filter fun z => ¬ P z).filter fun z => u z ∈ S ∧ v z ∈ S) := by
    ext z
    simp only [D, mem_filter]
    constructor
    · rintro ⟨⟨hz, _, h⟩, hp⟩
      exact ⟨⟨hz, hp⟩, h⟩
    · rintro ⟨⟨hz, hp⟩, h⟩
      exact ⟨⟨hz, fun h' => isolated z hz h' h.1, h⟩, hp⟩
  have h := filter_card_add_filter_neg_card_eq_card (s := D) P
  rw [h1, h2] at h
  exact h.symm

end Witnesses

def score (x : ℝ) := (x - 1) / (1 + x)
def energy (x : ℝ) := (x - 1)^2 / (1 + x)
def second (x a : ℝ) := (x - 1)^2 / (1 + a)
def third (x a : ℝ) := (x - 1)^2 * (1 + x) / (1 + a)^2

theorem score_bound {x : ℝ} (hx : 0 ≤ x) : |score x| ≤ 1 := by
  have h : 0 < 1 + x := by linarith
  unfold score
  rw [abs_div, abs_of_pos h, div_le_iff₀ h, abs_le]
  constructor <;> linarith

theorem contrast (x : ℝ) : score x * (x - 1) = energy x := by
  unfold score energy
  rw [div_mul_eq_mul_div, sq]

theorem variance_charge {x : ℝ} (hx : 0 ≤ x) :
    score x ^ 2 * (1 + x) = energy x := by
  have h : 0 < 1 + x := by linarith
  unfold score energy
  field_simp
  ring

theorem root_charge {x : ℝ} (hx : 0 ≤ x) :
    (Real.sqrt x - 1)^2 ≤ energy x := by
  unfold energy
  rw [le_div_iff₀ (by positivity : 0 < 1 + x)]
  generalize hz : Real.sqrt x = z
  have hz' : z ^ 2 = x := hz ▸ Real.sq_sqrt hx
  have hn : 0 ≤ z := hz ▸ Real.sqrt_nonneg x
  rw [← hz']
  nlinarith [mul_nonneg hn (sq_nonneg (z - 1))]

theorem host_upper {x a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) :
    energy x ≤ 4 * (energy a + (x - a)^2 / (1 + a)) := by
  have hp : 0 < 1 + a := by linarith
  have hq : 0 < 1 + x := by linarith
  unfold energy
  rw [← add_div, ← mul_div_assoc]
  by_cases h : 1 + a ≤ 2 * (1 + x)
  · rw [div_le_div_iff₀ hq hp]
    calc
      _ ≤ (x - 1)^2 * (2 * (1 + x)) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ ≤ _ := by
        nlinarith [mul_nonneg (sq_nonneg (x - 2*a + 1)) hq.le]
  · calc
      _ ≤ 1 + x := by rw [div_le_iff₀ hq]; nlinarith
      _ ≤ _ := by
        rw [le_div_iff₀ hp]
        nlinarith [mul_nonneg (show 0 ≤ a - 2*x - 1 by linarith)
          (show 0 ≤ 3*a - 2*x + 1 by linarith), sq_nonneg (a - 1),
          mul_nonneg (show 0 ≤ a - x by linarith) hp.le]

theorem quadratic {x a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (t : ℝ) :
    2*t * second x a ≤ energy x + t^2 * third x a := by
  have hp : 0 < 1 + a := by linarith
  have hq : 0 < 1 + x := by linarith
  apply sub_nonneg.mp
  have he : energy x + t^2 * third x a - 2*t * second x a =
      ((x - 1) * ((1 + a) - t * (1 + x)))^2 / ((1 + x)*(1 + a)^2) := by
    unfold second energy third
    field_simp
    ring
  rw [he]
  positivity

theorem recovered_energy {ι : Type*} (s : Finset ι) (x a : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i) (ha : ∀ i ∈ s, 0 ≤ a i) :
    (∑ i ∈ s, second (x i) (a i))^2 ≤
      (∑ i ∈ s, energy (x i)) * ∑ i ∈ s, third (x i) (a i) := by
  let M := ∑ i ∈ s, second (x i) (a i)
  let T := ∑ i ∈ s, third (x i) (a i)
  let F := ∑ i ∈ s, energy (x i)
  have h (t : ℝ) : 2*t*M ≤ F + t^2*T := by
    unfold M T F
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun i hi => quadratic (hx i hi) (ha i hi) t
  change M ^ 2 ≤ F * T
  have hT : 0 ≤ T := by
    apply sum_nonneg
    intro i hi
    have := hx i hi
    unfold third
    positivity
  rcases hT.eq_or_lt with h0 | hpos
  · have hm : M = 0 := by
      by_contra hne
      have hh := h ((F + 1) / (2*M))
      rw [← h0] at hh
      have he : 2 * ((F + 1) / (2*M)) * M = F + 1 := by field_simp; ring
      rw [he, mul_zero] at hh
      linarith
    rw [hm, ← h0]
    simp
  · have hh := h (M / T)
    have e1 : 2*(M/T)*M = 2*M^2/T := by field_simp; ring
    have e2 : (M/T)^2*T = M^2/T := by field_simp; ring
    rw [e1, e2] at hh
    apply (div_le_iff₀ hpos).mp
    rw [mul_div_assoc] at hh
    linarith

def capped (v u : ℝ) := if v ≤ 2*u then v else 0

theorem cap_error {v u : ℝ} (hu : 0 ≤ u) :
    |capped v u - u| ≤ |v - u| := by
  unfold capped
  split
  · exact le_rfl
  · rw [zero_sub, abs_neg, abs_of_nonneg hu]
    linarith [le_abs_self (v - u)]

theorem masked_product {v w u : ℝ} (hv : 0 ≤ v) (hu : 0 ≤ u) :
    |capped v u * capped w u - u^2| ≤ 2*u*(|v-u| + |w-u|) := by
  have hc : |capped v u| ≤ 2*u := by
    unfold capped
    split <;> simp [abs_of_nonneg hv] <;> linarith
  rw [show capped v u * capped w u - u^2 =
    capped v u * (capped w u - u) + u * (capped v u - u) by ring]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul, abs_mul, abs_of_nonneg hu, add_comm |v-u|, mul_add]
  exact add_le_add (mul_le_mul hc (cap_error hu) (abs_nonneg _) (by positivity))
    (mul_le_mul (by linarith) (cap_error hu) (abs_nonneg _) (by positivity))

/-! Section 9. A cell may be a label and a non-null rank together.
The sums need not be probability measures on the retained cells. -/
section Screening
variable {ι : Type*} (s : Finset ι) (p q : ι → ℝ)

theorem discarded_mass (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i) :
    (∑ i ∈ s.filter (fun i => 2*p i < q i), p i) ≤
      6 * ∑ i ∈ s, (Real.sqrt (q i) - Real.sqrt (p i))^2 := by
  rw [sum_filter, mul_sum]
  apply sum_le_sum
  intro i hi
  split
  · rename_i h
    nlinarith only [h, Real.sq_sqrt (hp i hi), Real.sq_sqrt (hq i hi),
      sq_nonneg (2 * Real.sqrt (q i) - 3 * Real.sqrt (p i))]
  · positivity

theorem retained_difference (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hc : ∀ i ∈ s, q i ≤ 2 * p i) :
    (∑ i ∈ s, |q i - p i|)^2 ≤
      (∑ i ∈ s, (Real.sqrt (q i) - Real.sqrt (p i))^2) * (6 * ∑ i ∈ s, p i) := by
  let f := fun i => |Real.sqrt (q i) - Real.sqrt (p i)|
  let g := fun i => Real.sqrt (q i) + Real.sqrt (p i)
  have hfg : (∑ i ∈ s, |q i - p i|) = ∑ i ∈ s, f i * g i := by
    apply sum_congr rfl
    intro i hi
    unfold f g
    conv_rhs =>
      rhs
      rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg (q i)) (Real.sqrt_nonneg (p i)))]
    rw [← abs_mul, (show ∀ a b : ℝ, (a - b) * (a + b) = a^2 - b^2 from by intros; ring), Real.sq_sqrt (hq i hi), Real.sq_sqrt (hp i hi)]
  rw [hfg]
  apply (sum_mul_sq_le_sq_mul_sq s f g).trans
  simp only [f, sq_abs]
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg (fun _ _ => sq_nonneg _))
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  unfold g
  nlinarith only [hc i hi, Real.sq_sqrt (hp i hi), Real.sq_sqrt (hq i hi),
    sq_nonneg (Real.sqrt (q i) - Real.sqrt (p i))]

theorem multiplicity_square (m : ι → ℕ) (hm : ∀ i ∈ s, m i ≤ 2) :
    (∑ i ∈ s, m i ^ 2) = (∑ i ∈ s, m i) + 2 * (s.filter fun i => m i = 2).card := by
  rw [Nat.mul_comm 2, ← Nat.nsmul_eq_mul, ← sum_const]
  rw [sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have h := hm i hi
  have cases : m i = 0 ∨ m i = 1 ∨ m i = 2 := by omega
  rcases cases with e|e|e <;> simp [e]

end Screening

end
end Conditioning.PairScore
