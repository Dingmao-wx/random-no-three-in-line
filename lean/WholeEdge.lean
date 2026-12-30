import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite and limiting steps of the whole-edge correction. -/
noncomputable section
namespace WholeEdge
open Finset Filter
open scoped Topology

/-- The third centred moment of the coefficient functional, with p = m/N. -/
theorem cubic (m N : ℝ) (h : N ≠ 0) (h₁ : N-1 ≠ 0) (h₂ : N-2 ≠ 0) :
    m*(m-1)*(m-2)/(N*(N-1)*(N-2)) -
      3*(m/N)*(m*(m-1)/(N*(N-1))) + 2*(m/N)^3 =
      2*(m/N)*(1-m/N)*(1-2*(m/N))/((N-1)*(N-2)) := by
  field_simp
  ring

def charge (q t : ℕ) := t - t/q

theorem charge_subadditive (q a b : ℕ) :
    charge q (a+b) ≤ charge q a + charge q b := by
  unfold charge
  have := Nat.add_div_le_add_div a b q
  omega

theorem charge_total (q : ℕ) (steps : List ℕ) :
    charge q steps.sum ≤ (steps.map (charge q)).sum := by
  induction steps with
  | nil => simp [charge]
  | cons a t ih =>
    simp only [List.sum_cons, List.map_cons]
    exact (charge_subadditive q a t.sum).trans (Nat.add_le_add_left ih _)

theorem last_two_charges (q : ℕ) (hq : 2 ≤ q) :
    charge q q = q-1 ∧ charge q (q+1) = q := by
  have h : (q+1)/q = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  unfold charge
  rw [h, Nat.div_self (by omega : 0 < q)]
  omega

variable {I V : Type*}

/-- Sum over all optional factors after a fixed greedy exploration.
No division is used, so some optional factors may be zero. -/
theorem optional_factors (free : Finset I) (f : I → ℝ) (w : ℝ) :
    (∑ A ∈ free.powerset, w * ∏ i ∈ A, f i) =
      w * ∏ i ∈ free, (1 + f i) := by
  rw [← mul_sum, prod_one_add]

/-- The hard edge has sign -1, and each difference contributes -1 at zero. -/
theorem empty_sign (q : ℕ) (a : ℝ) :
    -a * (-1:ℝ)^(q+1) = (-1:ℝ)^q * a := by
  rw [pow_succ]
  ring

/-- The ordered pair map chooses two of the vertices of each edge.
The other vertex factors are bounded by L in the hypothesis on w. -/
theorem pair_sum [DecidableEq V] (s : Finset I) (v : Finset V)
    (pair : I → V × V) (w : I → ℝ) (u : V → ℝ) (B L : ℝ)
    (hu : ∀ x, 0 ≤ u x) (hl : 0 ≤ L)
    (hm : ∀ i ∈ s, pair i ∈ v ×ˢ v)
    (hh : ∀ x ∈ v ×ˢ v, ((s.filter (fun i => pair i = x)).card : ℝ) ≤ B)
    (hw : ∀ i ∈ s, w i ≤ L * (u (pair i).1 * u (pair i).2)) :
    ∑ i ∈ s, w i ≤ B * L * (∑ x ∈ v, u x)^2 := by
  rw [← sum_fiberwise_of_maps_to hm w]
  calc
    _ ≤ ∑ x ∈ v ×ˢ v, B * (L * (u x.1 * u x.2)) := by
      apply sum_le_sum
      intro x hx
      refine (sum_le_card_nsmul _ _ (L * (u x.1 * u x.2)) ?_).trans ?_
      · intro i hi
        obtain ⟨his, he⟩ := mem_filter.mp hi
        exact he ▸ hw i his
      · rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hh x hx)
          (mul_nonneg hl (mul_nonneg (hu _) (hu _)))
    _ = _ := by
      rw [← mul_sum, ← mul_sum, sum_product, sq, sum_mul_sum, mul_assoc]

/-- The error at zero detects the error of the entire signed law.
All quantities are already multiplied by the target normalisation. -/
theorem void_test {edge label void rem : ℕ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hr : Tendsto rem atTop (𝓝 0))
    (he : ∀ n, 0 ≤ edge n) (hv : ∀ n, 0 ≤ void n)
    (hl : ∀ n, void n ≤ label n)
    (lo : ∀ n, a * edge n ≤ void n + rem n)
    (hi : ∀ n, label n ≤ b * edge n + rem n) :
    (Tendsto void atTop (𝓝 0) ↔ Tendsto label atTop (𝓝 0)) ∧
    (Tendsto label atTop (𝓝 0) ↔ Tendsto edge atTop (𝓝 0)) := by
  have h₁ : Tendsto label atTop (𝓝 0) → Tendsto void atTop (𝓝 0) :=
    fun h => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h hv hl
  have h₂ : Tendsto void atTop (𝓝 0) → Tendsto edge atTop (𝓝 0) := by
    intro h
    have k := (h.add hr).div_const a
    rw [zero_add, zero_div] at k
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds k he
      (fun n => (le_div_iff₀ ha).mpr (by rw [mul_comm]; exact lo n))
  have h₃ : Tendsto edge atTop (𝓝 0) → Tendsto label atTop (𝓝 0) := by
    intro h
    have k := (h.const_mul b).add hr
    rw [mul_zero, zero_add] at k
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds k
      (fun n => (hv n).trans (hl n)) hi
  exact ⟨⟨h₃ ∘ h₂, h₁⟩, ⟨h₂ ∘ h₁, h₃⟩⟩

/-- After division by p^(q-1), the core count is p^2 times the number
of edges on the degree sublevel. Only the tails need uniform constants. -/
theorem core_iff (edge : ℕ → ℝ) (core : ℕ → ℕ → ℝ) (tail : ℕ → ℝ)
    (ht : Tendsto tail atTop (𝓝 0))
    (lo : ∀ c, ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop, a * core c n ≤ edge n)
    (hi : ∀ c, ∀ᶠ n in atTop, edge n ≤ core c n + tail c) :
    (∃ b : ℝ, 0 < b ∧ ∀ᶠ n in atTop, b ≤ edge n) ↔
    (∃ c : ℕ, ∃ b : ℝ, 0 < b ∧ ∀ᶠ n in atTop, b ≤ core c n) := by
  constructor
  · rintro ⟨b,hb,h⟩
    obtain ⟨c,hc⟩ := (ht.eventually (gt_mem_nhds (half_pos hb))).exists
    refine ⟨c, b/2, half_pos hb, ?_⟩
    filter_upwards [h, hi c] with n hn hu
    change tail c < b/2 at hc
    linarith
  · rintro ⟨c,b,hb,h⟩
    obtain ⟨a,ha,hl⟩ := lo c
    refine ⟨a*b, mul_pos ha hb, ?_⟩
    filter_upwards [h, hl] with n hn hu
    exact (mul_le_mul_of_nonneg_left hn ha.le).trans hu

/-- Uniform conversion of an exponential one-site approximation to an
error for products of the intensities, at fixed length. -/
theorem product_perturbation (s : Finset I) (u ε : I → ℝ) (d : ℝ)
    (hu : ∀ i ∈ s, 0 ≤ u i) (he : ∀ i ∈ s, |ε i| ≤ d) :
    |(∏ i ∈ s, (u i * Real.exp (ε i))) - ∏ i ∈ s, u i|
      ≤ (∏ i ∈ s, u i) * (Real.exp (s.card*d) - 1) := by
  have hb : |∑ i ∈ s, ε i| ≤ (s.card : ℝ)*d := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa using sum_le_card_nsmul s (fun i => |ε i|) d he
  have h₁ := Real.exp_le_exp.mpr (abs_le.mp hb).2
  have h₂ := Real.add_one_le_exp (∑ i ∈ s, ε i)
  have h₃ := Real.add_one_le_exp (s.card*d)
  rw [prod_mul_distrib, ← Real.exp_sum, ← mul_sub_one, abs_mul,
    abs_of_nonneg (prod_nonneg hu)]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg hu)
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hb).1], by linarith⟩

end WholeEdge
