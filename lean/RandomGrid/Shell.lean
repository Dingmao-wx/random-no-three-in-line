import RandomGrid.AllDirections

/-! Counting the possible directions through a point at a fixed height. -/
namespace RandomGrid.Scan
open Finset
noncomputable section
open scoped Classical
variable {n : ℕ}

def first : Dir n → ℤ
  | none => 0
  | some a => a.val.a

def second : Dir n → ℤ
  | none => 1
  | some a => a.val.b

theorem first_nn (d : Dir n) : 0 ≤ first d := by
  cases d with
  | none => exact le_rfl
  | some a => exact a.val.pos.le

theorem coordinates_unique {d e : Dir n} (h : first d = first e)
    (h' : second d = second e) : d = e := by
  rcases d with _|a <;> rcases e with _|b
  · rfl
  · exact False.elim (b.val.pos.ne h)
  · exact False.elim (a.val.pos.ne' h)
  · exact congrArg some (Subtype.ext (PrimitiveLine.ext h h'
      ((level_zero a).trans (level_zero b).symm)))

theorem ht_max (d : Dir n) : ht d = max (first d).natAbs (second d).natAbs := by
  cases d <;> rfl

def shell (n h : ℕ) := (univ : Finset (Dir n)).filter (fun d => ht d = h)

theorem shell_card (n h : ℕ) : (shell n h).card ≤ 9*h := by
  by_cases h₀ : h = 0
  · have he : shell n h = ∅ := by
      apply eq_empty_of_forall_not_mem
      intro d hd
      exact (ht_pos d).ne' ((mem_filter.mp hd).2.trans h₀)
    simp [he]
  let encodeSide : Dir n → ℕ × ℤ := fun d =>
    if first d = h then (0,second d) else if second d = h then (1,first d) else (2,first d)
  let T := range 3 ×ˢ Icc (-(h:ℤ)) (h:ℤ)
  have side (d : Dir n) (hd : d ∈ shell n h) :
      0 ≤ first d ∧ max (first d).natAbs (second d).natAbs = h :=
    ⟨first_nn d,(ht_max d).symm.trans (mem_filter.mp hd).2⟩
  have bound : (shell n h).card ≤ T.card := by
    apply card_le_card_of_injOn encodeSide
    · intro d hd
      have := side d hd
      simp only [T,mem_coe,mem_product,mem_range,mem_Icc,encodeSide]
      split_ifs <;> simp only <;> omega
    · intro d hd e he hh
      have hd' := side d hd
      have he' := side e he
      unfold encodeSide at hh
      split_ifs at hh <;> simp only [Prod.mk.injEq] at hh <;>
        apply coordinates_unique <;> omega
  refine bound.trans ?_
  simp only [T,card_product,card_range,Int.card_Icc]
  omega

end
end RandomGrid.Scan
