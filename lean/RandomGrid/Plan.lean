import RandomGrid.ProductMask

/-! Concrete finite couplings. The auxiliary sample space may depend on the
outcomes of the previously exposed bits. -/
namespace RandomGrid.Coupling
open Finset
noncomputable section

structure BitJoint (r c : Bool → ℝ) where
  w : Bool → Bool → ℝ
  nn : ∀ a b, 0 ≤ w a b
  rows : ∀ a, ∑ b, w a b = r a
  cols : ∀ b, ∑ a, w a b = c b
  total : ∑ a, ∑ b, w a b = 1
  cost : w true false = max (r true - c true) 0

def commonBits {r c : Bool → ℝ} (hr : ∀ a, 0 ≤ r a) (hc : ∀ b, 0 ≤ c b)
    (sr : ∑ a, r a = 1) (sc : ∑ b, c b = 1) : BitJoint r c := by
  let x := r true
  let y := c true
  let d := max (x-y) 0
  let f : Bool → Bool → ℝ := fun a b =>
    if a then (if b then x-d else d) else (if b then y-x+d else 1-y-d)
  rw [Fintype.sum_bool] at sr sc
  have hx : 0 ≤ x := hr true
  have hy : 0 ≤ y := hc true
  have hX : x ≤ 1 := by unfold x; linarith [hr false]
  have hY : y ≤ 1 := by unfold y; linarith [hc false]
  have hd : 0 ≤ d := le_max_right _ _
  have dx : d ≤ x := max_le (by linarith) hx
  have dy : d ≤ 1-y := max_le (by linarith) (by linarith)
  have de : x-y ≤ d := le_max_left _ _
  refine ⟨f, ?_, ?_, ?_, ?_, rfl⟩
  · intro a b
    cases a <;> cases b <;> simp only [f, Bool.false_eq_true, if_false, if_true] <;> linarith
  · intro a
    cases a <;> simp only [Fintype.sum_bool, f, x, Bool.false_eq_true, if_false, if_true] <;> linarith
  · intro b
    cases b <;> simp only [Fintype.sum_bool, f, y, Bool.false_eq_true, if_false, if_true] <;> linarith
  · simp only [Fintype.sum_bool, f, Bool.false_eq_true, if_false, if_true]
    ring

variable {r c : Bool → ℝ}
theorem BitJoint.active (J : BitJoint r c) {a b : Bool} (h : 0 < J.w a b) :
    0 < r a ∧ 0 < c b := by
  constructor
  · rw [← J.rows a]
    exact h.trans_le (single_le_sum (fun b _ => J.nn a b) (mem_univ b))
  · rw [← J.cols b]
    exact h.trans_le (single_le_sum (fun a _ => J.nn a b) (mem_univ a))

theorem BitJoint.left (J : BitJoint r c) (f : Bool → Bool → ℝ) (g : Bool → ℝ)
    (he : ∀ a b, 0 < J.w a b → f a b = g a) :
    (∑ a, ∑ b, J.w a b * f a b) = ∑ a, r a * g a := by
  apply sum_congr rfl
  intro a _
  rw [← J.rows, sum_mul]
  apply sum_congr rfl
  intro b _
  rcases (J.nn a b).eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul]
  · rw [he a b h]

theorem BitJoint.right (J : BitJoint r c) (f : Bool → Bool → ℝ) (g : Bool → ℝ)
    (he : ∀ a b, 0 < J.w a b → f a b = g b) :
    (∑ a, ∑ b, J.w a b * f a b) = ∑ b, c b * g b := by
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [← J.cols, sum_mul]
  apply sum_congr rfl
  intro a _
  rcases (J.nn a b).eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul]
  · rw [he a b h]

def miss (a b : Bool) : ℝ := if a && !b then 1 else 0

theorem BitJoint.estimate (J : BitJoint r c) (f : Bool → Bool → ℝ)
    (g h : Bool → ℝ) (he : ∀ a b, 0 < J.w a b → f a b ≤ g a + h b + miss a b) :
    (∑ a, ∑ b, J.w a b * f a b) ≤
      (∑ a, r a * g a) + (∑ b, c b * h b) + max (r true - c true) 0 := by
  have hm : (∑ a, ∑ b, J.w a b * miss a b) = max (r true - c true) 0 := by
    simp [Fintype.sum_bool, miss, J.cost]
  rw [← J.left (fun a _ => g a) g (fun _ _ _ => rfl),
      ← J.right (fun _ b => h b) h (fun _ _ _ => rfl), ← hm]
  simp only [← sum_add_distrib]
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  rw [← mul_add, ← mul_add]
  rcases (J.nn a b).eq_or_lt with hz | hz
  · rw [← hz, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (he a b hz) hz.le

structure Plan (V : Type*) where
  idx : Type
  [fin : Fintype idx]
  w : idx → ℝ
  X : idx → Finset V
  Y : idx → Finset V
  nn : ∀ j, 0 ≤ w j
  total : ∑ j, w j = 1

attribute [instance] Plan.fin

variable {V : Type*} [DecidableEq V]
def Plan.empty (V : Type*) : Plan V where
  idx := Unit
  w := fun _ => 1
  X := fun _ => ∅
  Y := fun _ => ∅
  nn := fun _ => zero_le_one
  total := by simp

def Plan.eval (K : Plan V) (f : Finset V → Finset V → ℝ) :=
  ∑ j, K.w j * f (K.X j) (K.Y j)

def combine (i : V) (J : BitJoint r c) (K : Bool → Bool → Plan V) : Plan V where
  idx := Σ a : Bool, Σ b : Bool, (K a b).idx
  w := fun ⟨a,b,j⟩ => J.w a b * (K a b).w j
  X := fun ⟨a,b,j⟩ => push i a ((K a b).X j)
  Y := fun ⟨a,b,j⟩ => push i b ((K a b).Y j)
  nn := fun ⟨a,b,j⟩ => mul_nonneg (J.nn a b) ((K a b).nn j)
  total := by
    simp only [Fintype.sum_sigma, ← mul_sum, Plan.total, mul_one]
    exact J.total

theorem combine_eval (i : V) (J : BitJoint r c) (K : Bool → Bool → Plan V)
    (f : Finset V → Finset V → ℝ) :
    (combine i J K).eval f = ∑ a, ∑ b, J.w a b *
      (K a b).eval (fun X Y => f (push i a X) (push i b Y)) := by
  simp only [Plan.eval, combine, Fintype.sum_sigma, mul_sum, mul_assoc]

def loss (X Y : Finset V) := ((X \ Y).card : ℝ)

theorem loss_push {i : V} {X Y : Finset V} (hx : i ∉ X) (hy : i ∉ Y) (a b : Bool) :
    loss (push i a X) (push i b Y) = loss X Y + miss a b := by
  have h₁ : X \ insert i Y = X \ Y := by
    ext z
    by_cases he : z = i
    · subst z; simp [hx]
    · simp [he]
  have h₂ : insert i X \ Y = insert i (X \ Y) := by
    ext z
    by_cases he : z = i
    · subst z; simp [hy]
    · simp [he]
  have h₃ : i ∉ X \ Y := fun h => hx (mem_sdiff.mp h).1
  cases a <;> cases b <;> simp [loss, push, miss, insert_sdiff_insert, h₁, h₂, h₃]

def Supported (K : Plan V) (S : Finset V) (A B : Finset V → Prop) :=
  ∀ j, 0 < K.w j → K.X j ⊆ S ∧ K.Y j ⊆ S ∧ A (K.X j) ∧ B (K.Y j)

theorem eval_push {K : Plan V} {S : Finset V} {A B : Finset V → Prop}
    (hs : Supported K S A B) {i : V} (hi : i ∉ S) (a b : Bool) :
    K.eval (fun X Y => loss (push i a X) (push i b Y)) = K.eval loss + miss a b := by
  have he : (∑ j, K.w j * miss a b) = miss a b := by
    rw [← sum_mul, K.total, one_mul]
  unfold Plan.eval
  rw [← he, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rcases (K.nn j).eq_or_lt with hz | hz
  · simp [← hz]
  obtain ⟨hx, hy, _⟩ := hs j hz
  dsimp only
  rw [loss_push (fun h => hi (hx h)) (fun h => hi (hy h)), mul_add]

end
end RandomGrid.Coupling
