import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Deterministic implications in Multicolouring random restrictions with vertex demands. -/
namespace VertexDemands
open Finset
noncomputable section

variable {V E : Type*}

/-- Each edge has a support, a cost, and a row of nonnegative allocated costs. -/
theorem allocation_bound (edges : Finset E) (support : E → Finset V)
    (cost : E → ℝ) (a : V → ℝ) (price : ℝ) (pay : E → V → ℝ)
    (hn : ∀ e ∈ edges, ∀ x, 0 ≤ pay e x)
    (hrow : ∀ e ∈ edges, cost e = ∑ x ∈ support e, pay e x)
    (hcol : ∀ x, ∑ e ∈ edges, pay e x ≤ price * a x)
    (U : Finset V) (inside : Finset E) (hi : inside ⊆ edges)
    (hs : ∀ e ∈ inside, support e ⊆ U) :
    ∑ e ∈ inside, cost e ≤ price * ∑ x ∈ U, a x := by
  calc
    _ ≤ ∑ e ∈ inside, ∑ x ∈ U, pay e x := by
      apply sum_le_sum
      intro e he
      rw [hrow e (hi he)]
      exact sum_le_sum_of_subset_of_nonneg (hs e he) (fun x _ _ => hn e (hi he) x)
    _ = ∑ x ∈ U, ∑ e ∈ inside, pay e x := sum_comm
    _ ≤ ∑ x ∈ U, price * a x := by
      apply sum_le_sum
      intro x _
      exact (sum_le_sum_of_subset_of_nonneg hi (fun e he _ => hn e he x)).trans (hcol x)
    _ = _ := (mul_sum U a price).symm

/-- Restriction to a maximizing witness also certifies the reverse inequality. -/
theorem certified_optimum {ι : Type*} (cost mass : ι → ℝ) (p : ℝ)
    (positive : ∀ i, 0 < mass i)
    (bound : ∀ i, cost i ≤ p * mass i)
    (w : ι) (tight : cost w = p * mass w) :
    IsGreatest (Set.range fun i => cost i / mass i) p := by
  constructor
  · exact ⟨w, (div_eq_iff (positive w).ne').mpr tight⟩
  · rintro _ ⟨i, rfl⟩
    exact (div_le_iff₀ (positive i)).mpr (bound i)

/-- Dividing allocated cost by the probability that the vertex survives. -/
theorem conditional_load (edges : Finset E) (cost : E → ℝ) {a price : ℝ}
    (ha : 0 < a) (budget : ∑ e ∈ edges, cost e ≤ price * a) :
    ∑ e ∈ edges, cost e / a ≤ price := by
  rw [← sum_div]
  exact (div_le_iff₀ ha).mpr budget

theorem influence_squares (neighbors : Finset V) (d : V → ℝ) (pair h deg : ℝ)
    (hn : ∀ y ∈ neighbors, 0 ≤ d y)
    (hu : ∀ y ∈ neighbors, d y ≤ pair) (hp : 0 ≤ pair)
    (hs : ∑ y ∈ neighbors, d y ≤ h * deg) :
    ∑ y ∈ neighbors, (d y)^2 ≤ h * pair * deg := by
  calc
    _ ≤ ∑ y ∈ neighbors, pair * d y := sum_le_sum fun y hy => by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hu y hy) (hn y hy)
    _ = pair * ∑ y ∈ neighbors, d y := (mul_sum neighbors d pair).symm
    _ ≤ pair * (h * deg) := mul_le_mul_of_nonneg_left hs hp
    _ = _ := by ring

/-- A palette contains ordinary classes. Each copied class is still legal and
    the total multiplicity at every vertex covers its demand. -/
theorem palette_cover {ι κ : Type*} [DecidableEq V]
    (pal : Finset ι) (classes : ι → Finset κ) (verts : ι → κ → Finset V)
    (legal : Finset V → Prop) (assigned : V → ι → ℕ) (W : V → ℕ) (c : ℕ)
    (hl : ∀ i ∈ pal, ∀ j ∈ classes i, legal (verts i j))
    (hc : ∀ x, ∀ i ∈ pal, assigned x i ≤
      ∑ j ∈ classes i, if x ∈ verts i j then 1 else 0)
    (hw : ∀ x, W x ≤ c * ∑ i ∈ pal, assigned x i) :
    (∀ ij ∈ pal.sigma classes, legal (verts ij.1 ij.2)) ∧
    (∀ x, W x ≤ ∑ ij ∈ pal.sigma classes, if x ∈ verts ij.1 ij.2 then c else 0) ∧
    (∑ _ij ∈ pal.sigma classes, c) = c * ∑ i ∈ pal, (classes i).card := by
  refine ⟨?_, ?_, ?_⟩
  · intro ij h
    exact hl _ (mem_sigma.mp h).1 _ (mem_sigma.mp h).2
  · intro x
    rw [sum_sigma]
    apply (hw x).trans
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    apply (Nat.mul_le_mul_left c (hc x i hi)).trans
    rw [mul_sum]
    exact sum_le_sum fun j _ => by split <;> simp
  · rw [sum_sigma, mul_sum]
    exact sum_congr rfl fun i _ => by simp [Nat.mul_comm]

theorem fractional_lower (vertices : Finset V) (colors : Finset E)
    (weight : E → ℝ) (inc : E → V → ℝ) (score demand : V → ℝ) (limit : ℝ)
    (hw : ∀ i ∈ colors, 0 ≤ weight i) (hs : ∀ x ∈ vertices, 0 ≤ score x)
    (hc : ∀ x ∈ vertices, demand x ≤ ∑ i ∈ colors, weight i * inc i x)
    (hb : ∀ i ∈ colors, ∑ x ∈ vertices, inc i x * score x ≤ limit) :
    ∑ x ∈ vertices, demand x * score x ≤ (∑ i ∈ colors, weight i) * limit := by
  calc
    _ ≤ ∑ x ∈ vertices, (∑ i ∈ colors, weight i * inc i x) * score x :=
      sum_le_sum fun x hx => mul_le_mul_of_nonneg_right (hc x hx) (hs x hx)
    _ = ∑ i ∈ colors, weight i * ∑ x ∈ vertices, inc i x * score x := by
      simp_rw [sum_mul, mul_sum, mul_assoc]
      exact sum_comm
    _ ≤ ∑ i ∈ colors, weight i * limit :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hb i hi) (hw i hi)
    _ = _ := (sum_mul colors weight limit).symm

theorem power_tangent {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) (h : ℕ) :
    ((h : ℝ)+1)*z^h*y ≤ y^(h+1) + h*z^(h+1) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hh : 0 ≤ (y-z)*(y^(h+1)-z^(h+1)) := by
      rcases le_total z y with h1|h1
      · exact mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr (pow_le_pow_left₀ hz h1 _))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h1)
          (sub_nonpos.mpr (pow_le_pow_left₀ hy h1 _))
    push_cast
    simp only [pow_succ] at ih hh ⊢
    linarith only [mul_le_mul_of_nonneg_right ih hz, hh]

section Prices
variable [Fintype V] [Fintype E] (A : E → V → ℝ) (h : ℕ) (b : ℝ)

def load (u : V → ℝ) (e : E) := ∑ x, A e x * u x

def priceScore (z : E → ℝ) (x : V) :=
  (∑ e, ((h:ℝ)+1)*z e^h*A e x) - b

theorem price_sum (z : E → ℝ) (u : V → ℝ) :
    ∑ x, u x * priceScore A h b z x =
    (∑ e, ((h:ℝ)+1)*z e^h*load A u e) - b*∑ x, u x := by
  simp only [priceScore, load, mul_sub, sum_sub_distrib, mul_sum]
  congr 1
  · rw [sum_comm]
    exact sum_congr rfl fun e _ => sum_congr rfl fun x _ => by ring
  · exact sum_congr rfl fun x _ => mul_comm _ _

/-- Box test iff all block prices pass. Incidences may be nonnegative real weights. -/
theorem support_iff (a : V → ℝ) (ha : ∀ x, 0 ≤ a x) (hA : ∀ e x, 0 ≤ A e x) :
    (∀ u : V → ℝ, (∀ x, 0 ≤ u x) → (∀ x, u x ≤ a x) →
      ∑ e, load A u e ^ (h+1) ≤ b * ∑ x, u x) ↔
    (∀ z : E → ℝ, (∀ e, 0 ≤ z e) →
      ∑ x, a x * max (priceScore A h b z x) 0 ≤ (h:ℝ) * ∑ e, z e^(h+1)) := by
  have hload (u : V → ℝ) (hu : ∀ x, 0 ≤ u x) (e : E) : 0 ≤ load A u e :=
    sum_nonneg fun x _ => mul_nonneg (hA e x) (hu x)
  constructor
  · intro test z hz
    let u (x : V) := if 0 ≤ priceScore A h b z x then a x else 0
    have hu (x : V) : 0 ≤ u x := by unfold u; split <;> simp [ha x]
    have hua (x : V) : u x ≤ a x := by unfold u; split <;> simp [ha x]
    have hmax : ∑ x, a x * max (priceScore A h b z x) 0 =
        ∑ x, u x * priceScore A h b z x := by
      apply sum_congr rfl
      intro x _
      unfold u
      split
      · next hp => rw [max_eq_left hp]
      · next hp => rw [max_eq_right (le_of_not_ge hp), mul_zero, zero_mul]
    rw [hmax, price_sum]
    have ht := sum_le_sum (s := (univ : Finset E)) fun e _ =>
      power_tangent (hload u hu e) (hz e) h
    rw [sum_add_distrib, ← mul_sum] at ht
    linarith only [ht, test u hu hua]
  · intro test u hu hua
    let z := load A u
    have hz : ∀ e, 0 ≤ z e := hload u hu
    have hs : ∑ x, u x * priceScore A h b z x ≤ (h:ℝ) * ∑ e, z e^(h+1) := by
      apply le_trans _ (test z hz)
      exact sum_le_sum fun x _ =>
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (hu x)).trans
          (mul_le_mul_of_nonneg_right (hua x) (le_max_right _ _))
    rw [price_sum] at hs
    have he : (∑ e, ((h:ℝ)+1)*z e^h*load A u e) =
        ((h:ℝ)+1)*∑ e, z e^(h+1) := by
      rw [mul_sum]
      exact sum_congr rfl fun e _ => by rw [pow_succ, ← mul_assoc]
    rw [he] at hs
    change (∑ e, z e ^ (h+1)) ≤ _
    linarith only [hs]
end Prices

end
end VertexDemands
