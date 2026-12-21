import RandomGrid.MarkOptions

/-! One extension by a trial and at most two fresh marks. The trial
and marks are all distinct, and neither endpoint is introduced. -/
namespace RandomGrid.Scan.Params
open Finset Real
noncomputable section
open scoped Classical
variable {n : ℕ} {c : Params n} {x y i : Point n} {F A B : Finset (Point n)}

attribute [local irreducible] options

def enlarge (F : Finset (Point n)) (i : Point n) (A B : Finset (Point n)) :=
  insert i (F ∪ (A ∪ B))

structure ExtensionOK (c : Params n) (x y : Point n) (F : Finset (Point n))
    (i : Point n) (A B : Finset (Point n)) : Prop where
  separate : off x y i
  fresh : i ∉ F
  left : A ∈ c.options F x y i
  right : B ∈ c.options F y x i

theorem off_swap (h : off x y i) : off y x i := by
  intro he
  apply h
  unfold det at he ⊢
  linarith

namespace ExtensionOK
variable (h : ExtensionOK c x y F i A B)
include h

theorem disjoint : Disjoint A B := by
  rw [disjoint_left]
  intro j ha hb
  have hx := option_site (x := x) (y := y) (i := i) (F := F) (c := c) (T := A) h.left ha
  have hy := option_site (x := y) (y := x) (i := i) (F := F) (c := c) (T := B) h.right hb
  exact hx.2.1 (intersection_unique h.separate hx.1.symm hy.1.symm).symm

theorem old : Disjoint F (A ∪ B) := by
  rw [disjoint_left]
  intro j hj hu
  rcases mem_union.mp hu with ha|hb
  · exact (option_site (x := x) (y := y) (i := i) (F := F) (c := c) (T := A) h.left ha).2.2.2.2 hj
  · exact (option_site (x := y) (y := x) (i := i) (F := F) (c := c) (T := B) h.right hb).2.2.2.2 hj

theorem new_trial : i ∉ F ∪ (A ∪ B) := by
  intro hi
  rcases mem_union.mp hi with hf|hu
  · exact h.fresh hf
  rcases mem_union.mp hu with ha|hb
  · exact (option_site (x := x) (y := y) (i := i) (F := F) (c := c) (T := A) h.left ha).2.1 rfl
  · exact (option_site (x := y) (y := x) (i := i) (F := F) (c := c) (T := B) h.right hb).2.1 rfl

theorem endpoints (hx : x ∉ F) (hy : y ∉ F) :
    x ∉ enlarge F i A B ∧ y ∉ enlarge F i A B := by
  have xA : x ∉ A := fun ht => (option_site (x := x) (y := y) (i := i) (F := F) (c := c) (T := A) h.left ht).2.2.1 rfl
  have xB : x ∉ B := fun ht => (option_site (x := y) (y := x) (i := i) (F := F) (c := c) (T := B) h.right ht).2.2.2.1 rfl
  have yA : y ∉ A := fun ht => (option_site (x := x) (y := y) (i := i) (F := F) (c := c) (T := A) h.left ht).2.2.2.1 rfl
  have yB : y ∉ B := fun ht => (option_site (x := y) (y := x) (i := i) (F := F) (c := c) (T := B) h.right ht).2.2.1 rfl
  simp [enlarge,hx,hy,xA,xB,yA,yB,off_left h.separate,off_right h.separate]

theorem size : (enlarge F i A B).card ≤ F.card+3 := by
  rw [enlarge,card_insert_of_not_mem h.new_trial,card_union_of_disjoint h.old,
    card_union_of_disjoint h.disjoint]
  have := option_small h.left
  have := option_small h.right
  omega

theorem product (f : Point n → ℝ) :
    (∏ j ∈ enlarge F i A B, f j) =
      (∏ j ∈ F, f j)*f i*(∏ j ∈ A, f j)*(∏ j ∈ B, f j) := by
  rw [enlarge,prod_insert h.new_trial,prod_union h.old,prod_union h.disjoint]
  ring

end ExtensionOK
end
end RandomGrid.Scan.Params
