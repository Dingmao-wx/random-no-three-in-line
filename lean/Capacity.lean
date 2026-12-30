import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Feasibility of every rescaled prefix of a finite chain of prices. -/
noncomputable section
namespace Capacity

variable {ι : Type*}
abbrev Vec (ι : Type*) := ι → ℝ
def scale (t : ℝ) (v : Vec ι) : Vec ι := fun i => t * v i

/-- All fractional restrictions, including ones that split a block. -/
def Feasible (E M : Vec ι → ℝ) (x : Vec ι) : Prop :=
  ∀ y : Vec ι, 0 ≤ y → y ≤ x → E y ≤ M y

structure Laws (E M : Vec ι → ℝ) (r : ℕ) : Prop where
  zero : E 0 = 0
  degree : ∀ x, 0 ≤ x → ∀ t : ℝ, 0 < t → E (scale t x) = t^r * E x
  inc : ∀ u v w, 0 ≤ u → u ≤ v → 0 ≤ w → E (u+w)-E u ≤ E (v+w)-E v
  add : ∀ x y, M (x+y) = M x + M y
  degreeOne : ∀ x t, M (scale t x) = t * M x
  pos : ∀ x, 0 ≤ x → 0 ≤ M x

/-- The optimality inequality only needs to be checked against extensions. -/
def Priced (E M : Vec ι → ℝ) (A B : Vec ι) (q : ℝ) : Prop :=
  ∀ w : Vec ι, 0 ≤ w → w ≤ B → E (A+w)-q*M (A+w) ≤ E A-q*M A

theorem split {x y B : Vec ι} {t : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 < t) (h : y ≤ x + scale t B)
    (hb : 0 ≤ B) :
    ∃ u w : Vec ι, 0 ≤ u ∧ u ≤ x ∧ 0 ≤ w ∧ w ≤ B ∧ y = u + scale t w := by
  let u : Vec ι := fun i => min (y i) (x i)
  let w : Vec ι := fun i => (y i - u i)/t
  refine ⟨u, w, fun i => le_min (hy i) (hx i), fun i => min_le_right _ _,
    fun i => div_nonneg (sub_nonneg.mpr (min_le_left _ _)) ht.le, ?_, ?_⟩
  · intro i
    apply (div_le_iff₀ ht).mpr
    have hh : y i ≤ x i + t * B i := h i
    have hp : 0 ≤ t * B i := mul_nonneg ht.le (hb i)
    dsimp [u]
    rcases le_total (y i) (x i) with hi | hi
    · rw [min_eq_left hi]
      linarith
    · rw [min_eq_right hi]
      linarith
  · funext i
    change y i = u i + t*((y i-u i)/t)
    rw [mul_div_cancel₀ _ ht.ne']
    ring

variable {E M : Vec ι → ℝ} {r : ℕ}

theorem extension (h : Laws E M r) {x A B : Vec ι} {q t : ℝ}
    (hx : 0 ≤ x) (hb : 0 ≤ B) (ht : 0 < t) (hc : t^r*q = t)
    (hprev : x ≤ scale t A) (hq : Priced E M A B q)
    (hf : Feasible E M x) : Feasible E M (x + scale t B) := by
  intro y hy hle
  obtain ⟨u, w, hu, hux, hw, hwb, rfl⟩ := split hx hy ht hle hb
  let v : Vec ι := fun i => u i/t
  have hv : 0 ≤ v := fun i => div_nonneg (hu i) ht.le
  have ha : v ≤ A := by
    intro i
    apply (div_le_iff₀ ht).mpr
    rw [mul_comm]
    exact (hux.trans hprev) i
  have ep := hq w hw hwb
  rw [h.add] at ep
  have ee : E (v+w)-E v ≤ q*M w := by linarith [h.inc v A w hv ha hw]
  have rel : scale t v = u := by
    funext i
    exact mul_div_cancel₀ (u i) ht.ne'
  have eq : u + scale t w = scale t (v+w) := by
    rw [← rel]
    funext i
    exact (mul_add t (v i) (w i)).symm
  have de : E u = t^r*E v := by rw [← h.degree v hv t ht, rel]
  have aux := mul_le_mul_of_nonneg_left ee (pow_nonneg ht.le r)
  rw [← mul_assoc, hc] at aux
  rw [h.add, h.degreeOne, eq, h.degree (v+w) (fun i => add_nonneg (hv i) (hw i)) t ht]
  linarith [hf u hu hux]

/-- Unscaled prefix, scaled output, last multiplier and total price paid.
An initial prefix can be discarded as in the proof of Corollary 1.3. -/
inductive Chain (E M : Vec ι → ℝ) (r : ℕ) (D : Vec ι) : Vec ι → Vec ι → ℝ → ℝ → Prop
  | start (ha : 0 ≤ D) : Chain E M r D D 0 0 0
  | step {A x : Vec ι} {s cost : ℝ} (prev : Chain E M r D A x s cost)
      {B : Vec ι} (hb : 0 ≤ B) {t q : ℝ} (ht : 0 < t) (hst : s ≤ t)
      (hc : t^r*q = t) (hp : Priced E M A B q) :
      Chain E M r D (A+B) (x+scale t B) t (cost+q*M B)

theorem chain_invariant (h : Laws E M r) {D A x : Vec ι} {s cost : ℝ}
    (chain : Chain E M r D A x s cost) :
    0 ≤ A ∧ 0 ≤ x ∧ x ≤ scale s A ∧ Feasible E M x := by
  induction chain with
  | start ha =>
    refine ⟨ha, le_rfl, ?_, ?_⟩
    · intro i
      change (0:ℝ) ≤ 0 * D i
      simp
    · intro y hy hy'
      rw [le_antisymm hy' hy, h.zero]
      exact h.pos 0 le_rfl
  | @step A x s cost prev B hb t q ht hst hc hp ih =>
    obtain ⟨ha, hx, hprev, hf⟩ := ih
    have upper : x ≤ scale t A :=
      fun i => (hprev i).trans (mul_le_mul_of_nonneg_right hst (ha i))
    refine ⟨fun i => add_nonneg (ha i) (hb i),
      fun i => add_nonneg (hx i) (mul_nonneg ht.le (hb i)), ?_,
      extension h hx hb ht hc upper hp hf⟩
    intro i
    change x i + t * B i ≤ t * (A i + B i)
    rw [mul_add]
    exact add_le_add (upper i) le_rfl

theorem cubic_tangent (q t u : ℝ) (ht : 0 < t) (hu : 0 ≤ u) (hc : t^3*q=t) :
    3*u ≤ 2*t + u^3*q := by
  have hh : t^2*q = 1 := by
    apply mul_left_cancel₀ ht.ne'
    linarith
  apply le_of_mul_le_mul_left _ (pow_pos ht 2)
  have pos := mul_nonneg (sq_nonneg (t-u)) (show 0 ≤ 2*t+u by linarith)
  have aux := congrArg (fun z : ℝ => u^3*z) hh
  dsimp at aux
  linarith

/-- Summed Jensen tangent for a finite chain with discarded prefix D. -/
theorem cubic_chain_bound (h : Laws E M 3) {D A x : Vec ι} {s cost : ℝ}
    (chain : Chain E M 3 D A x s cost) (u : ℝ) (hu : 0 ≤ u) :
    3*u*(M A-M D) ≤ 2*M x + u^3*cost := by
  induction chain with
  | start ha =>
    linarith [h.pos 0 le_rfl]
  | @step A x s cost prev B hb t q ht hst hc hp ih =>
    rw [h.add, h.add, h.degreeOne]
    have aux := mul_le_mul_of_nonneg_right (cubic_tangent q t u ht hu hc) (h.pos B hb)
    linarith

theorem cubic_gap (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |y-x|^3 ≤ y^3-x^3-3*x^2*(y-x) := by
  rcases le_total x y with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [mul_nonneg hx (sq_nonneg (y-x))]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [mul_nonneg (show 0 ≤ x+2*y by linarith) (sq_nonneg (y-x))]

/-- Cubic mass guarantee for exact prices or a mesh with upper cost e. -/
theorem cubic_extension (h : Laws E M 3) {A x : Vec ι} {s cost e u : ℝ}
    (chain : Chain E M 3 0 A x s cost) (hu : 0 ≤ u) (he : cost ≤ e)
    (heq : u^2*e = M A) : Feasible E M x ∧ u*M A ≤ M x := by
  refine ⟨(chain_invariant h chain).2.2.2, ?_⟩
  have aux := cubic_chain_bound h chain u hu
  have hz := h.add 0 0
  rw [zero_add] at hz
  have hzero : M 0 = 0 := by linarith
  rw [hzero] at aux
  have hp := mul_le_mul_of_nonneg_left he (pow_nonneg hu 3)
  have eq := congrArg (fun z : ℝ => u*z) heq
  dsimp at eq
  linarith

theorem nested_prices (p q gain m : ℝ) (h : p < q) (hm : 0 ≤ m)
    (hl : q*m ≤ gain) (hu : gain ≤ p*m) : m = 0 := by
  by_contra hne
  have hp := mul_lt_mul_of_pos_right h (lt_of_le_of_ne hm (Ne.symm hne))
  linarith

theorem holder_step (a β c d g : ℝ) (hd : 0 < d)
    (h : a*β*d^3 ≤ c*g*d) : a*β*d^2 ≤ c*g := by
  apply le_of_mul_le_mul_right _ hd
  linarith

end Capacity
