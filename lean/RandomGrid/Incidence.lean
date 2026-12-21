import RandomGrid.RetainedIncrement

/-! Summing line estimates with no repeated charge to a pair of
distinct sites. The index type can include empty projection levels. -/
namespace RandomGrid.Tagged
open Finset Coupling
noncomputable section

variable {α : Type*} {n : ℕ} {I : Finset α}
    {lines : α → Finset (Letter n)} {s : Finset (Letter n)}

structure LineFamily (I : Finset α) (lines : α → Finset (Letter n)) (s : Finset (Letter n)) : Prop where
  sub : ∀ d ∈ I, lines d ⊆ s
  collinear : ∀ d ∈ I, ∀ x ∈ lines d, ∀ y ∈ lines d, ∀ z ∈ lines d, det x.1 y.1 z.1 = 0
  unique : ∀ d ∈ I, ∀ e ∈ I, ∀ x ∈ lines d, ∀ y ∈ lines d, x ∈ lines e →
    y ∈ lines e → x.1 ≠ y.1 → d = e

namespace LineFamily
variable (L : LineFamily I lines s)
include L

theorem pair_sum (F : α → Letter n → Letter n → ℝ) (B : Letter n → Letter n → ℝ)
    (hb : ∀ x ∈ s, ∀ y ∈ s, 0 ≤ B x y)
    (hf : ∀ d ∈ I, ∀ x ∈ lines d, ∀ y ∈ lines d, F d x y ≤ B x y)
    (hz : ∀ d ∈ I, ∀ x ∈ lines d, ∀ y ∈ lines d, x.1 = y.1 → F d x y = 0) :
    (∑ d ∈ I, ∑ x ∈ lines d, ∑ y ∈ lines d, F d x y) ≤ ∑ x ∈ s, ∑ y ∈ s, B x y := by
  classical
  let U := fun d x y => if x ∈ lines d ∧ y ∈ lines d ∧ x.1 ≠ y.1 then F d x y else 0
  have he (d : α) (hd : d ∈ I) :
      (∑ x ∈ lines d, ∑ y ∈ lines d, F d x y) = ∑ x ∈ s, ∑ y ∈ s, U d x y := by
    refine Eq.trans ?_ (sum_subset (f := fun x => ∑ y ∈ s, U d x y) (L.sub d hd)
      (fun x _ hx => by simp [U,hx]))
    apply sum_congr rfl
    intro x hx
    refine Eq.trans ?_ (sum_subset (f := U d x) (L.sub d hd) (fun y _ hy => by simp [U,hy]))
    apply sum_congr rfl
    intro y hy
    by_cases hn : x.1 = y.1
    · simp [U,hn,hz d hd x hx y hy hn]
    · simp [U,hn,hx,hy]
  rw [sum_congr rfl he,sum_comm]
  apply sum_le_sum
  intro x hx
  rw [sum_comm]
  apply sum_le_sum
  intro y hy
  by_cases hh : ∃ d ∈ I, x ∈ lines d ∧ y ∈ lines d ∧ x.1 ≠ y.1
  · obtain ⟨d,hd,hx',hy',hne⟩ := hh
    rw [sum_eq_single_of_mem d hd]
    · simpa only [U,if_pos (show x ∈ lines d ∧ y ∈ lines d ∧ x.1 ≠ y.1 from ⟨hx',hy',hne⟩)]
        using hf d hd x hx' y hy'
    · intro e he' hne'
      exact if_neg (fun h => hne' (L.unique e he' d hd x h.1 y h.2.1 hx' hy' hne))
  · have hzero : ∑ d ∈ I, U d x y = 0 :=
      sum_eq_zero fun d hd => if_neg (fun h => hh ⟨d,hd,h⟩)
    rw [hzero]
    exact hb _ hx _ hy

theorem bad_sum (w : Letter n → ℝ) (bad : Letter n → Letter n → Prop) (hw : ∀ x, 0 ≤ w x) :
    ∑ d ∈ I, Line.badMass (lines d) w Prod.fst bad ≤ Line.badMass s w Prod.fst bad := by
  classical
  let B := fun x y : Letter n => if x.1 ≠ y.1 ∧ bad x y then w x * w y else 0
  apply L.pair_sum (fun _ => B) B
  · intro x _ y _
    unfold B
    split
    · exact mul_nonneg (hw _) (hw _)
    · exact le_rfl
  · intros; exact le_rfl
  · intro _ _ x _ y _ he
    simp [B,he]

theorem triple_sum (w : Letter n → ℝ) (bad : Letter n → Letter n → Prop)
    (hw : ∀ x, 0 ≤ w x) :
    ∑ d ∈ I, Line.available (lines d) w Prod.fst bad ≤
      ∑ x ∈ s, ∑ y ∈ s, ∑ z ∈ s, indicator y z x * Line.triple w Prod.fst bad x y z := by
  classical
  let T := Line.triple w Prod.fst bad
  have hnn (x y z : Letter n) : 0 ≤ indicator y z x * T x y z := by
    apply mul_nonneg
    · unfold indicator; split <;> norm_num
    · unfold T Line.triple
      split
      · exact mul_nonneg (mul_nonneg (hw _) (hw _)) (hw _)
      · exact le_rfl
  apply L.pair_sum (fun d x y => ∑ z ∈ lines d, T x y z)
    (fun x y => ∑ z ∈ s, indicator y z x * T x y z)
  · intro x _ y _
    exact sum_nonneg fun z _ => hnn _ _ _
  · intro d hd x hx y hy
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (L.sub d hd) (fun _ _ _ => hnn _ _ _))
    apply sum_le_sum
    intro z hz
    unfold T Line.triple
    split
    next h =>
      have he : star x y z := ⟨h.1.1,h.2.1.1,h.2.2.1,L.collinear d hd x hx y hy z hz⟩
      rw [indicator,if_pos he,one_mul]
    next => rw [mul_zero]
  · intro d _ x _ y _ he
    apply sum_eq_zero
    intro z _
    simp [T,Line.triple,Line.allowed,he]

end LineFamily
end
end RandomGrid.Tagged
