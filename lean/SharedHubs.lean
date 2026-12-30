import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Algebraic and limit steps for isolate experiments with shared vertices. -/
noncomputable section
namespace SharedHubs
open Filter Topology Real

/-- Sixth cumulant from the first six raw moments, by the triangular recurrence. -/
def sixth (a b c d e f : ℝ) : ℝ :=
  let k₂ := b - a*a
  let k₃ := c - a*b - 2*k₂*a
  let k₄ := d - a*c - 3*k₂*b - 3*k₃*a
  let k₅ := e - a*d - 4*k₂*c - 6*k₃*b - 4*k₄*a
  f - a*e - 5*k₂*d - 10*k₃*c - 10*k₄*b - 5*k₅*a

theorem half_polynomial (x : ℝ) :
    sixth x 1 (2*x) 3 (8*x) 15 =
    -4*x^2*(7 - 30*x^2 + 30*(x^2)^2) := by
  unfold sixth
  ring

theorem quadratic_lower (v : ℝ) (hv : 7/11 ≤ v) :
    7/121 ≤ 7-30*v+30*v^2 := by
  nlinarith [sq_nonneg (v-7/11)]

theorem half_negative (x : ℝ) (hx : x^2 = 2/π) :
    sixth x 1 (2*x) 3 (8*x) 15 < 0 := by
  have hv : 7/11 ≤ x^2 := by
    rw [hx, le_div_iff₀ Real.pi_pos]
    linarith [Real.pi_lt_d4]
  rw [half_polynomial]
  exact mul_neg_of_neg_of_pos (by linarith)
    (lt_of_lt_of_le (by norm_num) (quadratic_lower _ hv))

theorem centered_formula (b c d f : ℝ) :
    sixth 0 b c d 0 f = f - 15*(d-3*b^2)*b - 10*c^2 - 15*b^3 := by
  unfold sixth
  ring

/-- Conditions forced by a nonnegative centred sixth moment at every root order. -/
def RootCondition (y : ℝ) : Prop :=
  ∃ a b : ℝ, ∀ n : ℕ, 0 < n → 0 ≤ y + a/(n:ℝ) + b/(n:ℝ)^2

theorem root_nonneg {y : ℝ} (h : RootCondition y) : 0 ≤ y := by
  obtain ⟨a,b,h⟩ := h
  have ha : Tendsto (fun n : ℕ => a / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hb : Tendsto (fun n : ℕ => b / (n:ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have ht := ((tendsto_const_nhds (x := y)).add ha).add hb
  rw [add_zero, add_zero] at ht
  exact ge_of_tendsto ht ((eventually_gt_atTop 0).mono h)

theorem exponent_upper (x u t : ℝ) (hu : 0 ≤ u) (ht : 0 ≤ t) :
    (t/2+u)*|x| - (t/2+u)^2/2 ≤ t*|x|/2 - t^2/8 + x^2/2 := by
  nlinarith [sq_nonneg (|x|-u), sq_abs x, mul_nonneg ht hu]

/-- The limiting raw moments are supplied as hypotheses, along any sequence.
Hence the obstruction holds eventually and not only in the limit. -/
theorem eventual_obstruction {x : ℝ} (hx : x^2 = 2/π)
    {a b c d e f : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 x)) (hb : Tendsto b atTop (𝓝 1))
    (hc : Tendsto c atTop (𝓝 (2*x))) (hd : Tendsto d atTop (𝓝 3))
    (he : Tendsto e atTop (𝓝 (8*x))) (hf : Tendsto f atTop (𝓝 15)) :
    ∀ᶠ n in atTop, ¬ RootCondition (sixth (a n) (b n) (c n) (d n) (e n) (f n)) := by
  have ht : Tendsto (fun n => sixth (a n) (b n) (c n) (d n) (e n) (f n)) atTop
      (𝓝 (sixth x 1 (2*x) 3 (8*x) 15)) := by
    unfold sixth
    dsimp
    repeat' first | assumption | exact tendsto_const_nhds | apply Tendsto.sub | apply Tendsto.mul
  filter_upwards [ht.eventually_lt tendsto_const_nhds (half_negative x hx)] with n hn
  exact fun h => (not_lt_of_ge (root_nonneg h)) hn

section Parity
variable {α : Type*} [DecidableEq α]

def toggle (j : α) (s : Finset α) :=
  if j ∈ s then s.erase j else insert j s

theorem toggle_involution (j : α) : Function.Involutive (toggle j) := by
  intro s
  by_cases h : j ∈ s
  · simp [toggle, h, Finset.insert_erase h]
  · simp [toggle, h]

theorem toggle_restriction (s rows : Finset α) (j : α) (h : j ∉ rows) :
    toggle j s ∩ rows = s ∩ rows := by
  ext i
  by_cases hi : i = j
  · subst i
    simp [h]
  · by_cases h' : j ∈ s <;> simp [toggle, hi, h']

theorem toggle_parity (j : α) (s : Finset α) :
    (toggle j s).card % 2 = 1 - s.card % 2 := by
  unfold toggle
  split
  · rename_i h
    have hs := Finset.card_erase_add_one h
    omega
  · rename_i h
    simp only [Finset.card_insert_of_not_mem h]
    omega

end Parity

/-- A sequence of nonnegative sixth moments consistent with the
centred cumulants of all proposed roots forces the root condition. -/
theorem roots_to_condition (u v w y : ℝ) (f : ℕ → ℝ)
    (hf : ∀ n : ℕ, 0 < n → 0 ≤ f n)
    (h : ∀ n : ℕ, 0 < n →
      sixth 0 (u/n) (v/n) (w/n + 3*(u/n)^2) 0 (f n) = y/n) :
    RootCondition y := by
  refine ⟨15*w*u+10*v^2, 15*u^3, ?_⟩
  intro n hn
  have hpos : 0 < (n : ℝ) := by exact_mod_cast hn
  have he := h n hn
  rw [centered_formula] at he
  have hid : y + (15*w*u+10*v^2)/(n:ℝ) + 15*u^3/(n:ℝ)^2 = n*f n := by
    rw [← div_mul_cancel₀ y hpos.ne', ← he]
    field_simp
    ring
  rw [hid]
  exact mul_nonneg hpos.le (hf n hn)

/-- Uniform bound on the sum of squared discarded eigenvalues. -/
theorem sum_squares_bound {α : Type*} (s : Finset α) (f : α → ℝ) (C b : ℝ)
    (hb : 0 ≤ b) (hs : ∑ i ∈ s, f i ≤ C)
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ b) :
    ∑ i ∈ s, (f i)^2 ≤ b*C := by
  calc
    _ ≤ ∑ i ∈ s, b * f i := by
      apply Finset.sum_le_sum
      intro i hi
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hf i hi).2 (hf i hi).1
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hs hb

/-- Quadratic forms along one direction. Here x is the squared
column length and q the weighted squared directional coefficient. -/
def clipped {α : Type*} (s : Finset α) (x q : α → ℝ) : ℝ :=
  ∑ i ∈ s, q i / (1+x i)

def retained {α : Type*} (s : Finset α) (x q : α → ℝ) (b : ℝ) : ℝ :=
  ∑ i ∈ s, if x i ≤ b then q i else 0

theorem directional_bounds {α : Type*} (s : Finset α) (x q : α → ℝ)
    (b C : ℝ) (hb : 0 ≤ b) (hx : ∀ i ∈ s, 0 ≤ x i)
    (hq : ∀ i ∈ s, 0 ≤ q i) (hc : ∑ i ∈ s, q i ≤ C) :
    retained s x q b ≤ (1+b)*clipped s x q ∧
    clipped s x q ≤ retained s x q b + C/(1+b) := by
  have hp : 0 < 1+b := by linarith
  unfold retained clipped
  constructor
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hxi := hx i hi
    have hqi := hq i hi
    split
    · rename_i h
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      nlinarith
    · positivity
  · calc
      _ ≤ ∑ i ∈ s, ((if x i ≤ b then q i else 0) + q i/(1+b)) := by
        apply Finset.sum_le_sum
        intro i hi
        have hxi := hx i hi
        have hqi := hq i hi
        split
        · exact le_add_of_le_of_nonneg
            (div_le_self hqi (by linarith)) (by positivity)
        · rename_i h
          rw [zero_add]
          exact div_le_div_of_nonneg_left hqi hp (by linarith)
      _ ≤ _ := by
        rw [Finset.sum_add_distrib]
        gcongr
        simp only [div_eq_mul_inv, ← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right hc (by positivity)

/-- No integer multiset of even columns covers every row exactly once
when the number of rows is odd. -/
theorem even_no_cover {α β : Type*} (rows : Finset α) (cols : Finset β)
    (a : α → β → ℕ) (L : β → ℕ)
    (hr : Odd rows.card) (hc : ∀ j ∈ cols, Even (∑ i ∈ rows, a i j)) :
    ¬ ∀ i ∈ rows, ∑ j ∈ cols, a i j * L j = 1 := by
  intro h
  have he : Even (∑ j ∈ cols, (∑ i ∈ rows, a i j) * L j) := by
    apply Finset.even_sum
    intro j hj
    exact (hc j hj).mul_right _
  simp only [Finset.sum_mul] at he
  rw [Finset.sum_comm, Finset.sum_congr rfl h] at he
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Nat.cast_id] at he
  obtain ⟨k,hk⟩ := hr
  obtain ⟨l,hl⟩ := he
  omega

/-- Numerical lower bound in the three-row example from Section 7. -/
theorem separation_constant :
    (81:ℝ)/1000 < 5*Real.exp (-2)/8 - 8*Real.exp (-8) := by
  have he : Real.exp 2 = Real.exp 1 ^ 2 := by
    simpa only [Nat.cast_ofNat, mul_one] using Real.exp_nat_mul 1 2
  have hf : Real.exp 8 = Real.exp 1 ^ 8 := by
    simpa only [Nat.cast_ofNat, mul_one] using Real.exp_nat_mul 1 8
  have hlo : (27:ℝ)/10 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hhi : Real.exp 1 < (272:ℝ)/100 := by linarith [Real.exp_one_lt_d9]
  have hu : Real.exp 2 ≤ ((272:ℝ)/100)^2 := by
    rw [he]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le hhi.le _
  have hl : ((27:ℝ)/10)^8 ≤ Real.exp 8 := by
    rw [hf]
    exact pow_le_pow_left₀ (by norm_num) hlo.le _
  have ha := one_div_le_one_div_of_le (Real.exp_pos 2) hu
  have hb := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < (27/10)^8) hl
  rw [Real.exp_neg, Real.exp_neg]
  simp only [one_div] at ha hb
  linarith

end SharedHubs
