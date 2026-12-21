import RandomGrid.AllDirections

/-! Every pair of different sites has a unique joining direction. -/
namespace RandomGrid.Scan
open Directions Finset
noncomputable section
open scoped Classical

variable {n : ℕ} {x y z : Point n} {d e : Dir n}

theorem different_snd (h : x ≠ y) {a : ↥(normals n)}
    (he : key (some a) x = key (some a) y) : x.2 ≠ y.2 := by
  intro hy
  simp only [key,PrimitiveLine.value,hy,add_left_inj] at he
  have hh := mul_left_cancel₀ a.val.pos.ne' he
  exact h (Prod.ext (Fin.ext (by exact_mod_cast hh)) hy)

theorem key_unique (h : x ≠ y) (hd : key d x = key d y) (he : key e x = key e y) :
    d = e := by
  rcases d with _|a <;> rcases e with _|b
  · rfl
  · exact False.elim (different_snd h he (Fin.ext (by simpa [key] using hd)))
  · exact False.elim (different_snd h hd (Fin.ext (by simpa [key] using he)))
  · let u : PrimitiveLine := {a.val with level := a.val.value x}
    let v : PrimitiveLine := {b.val with level := b.val.value x}
    have hh := u.unique v h rfl hd.symm rfl he.symm
    have ha := congrArg PrimitiveLine.a hh
    have hb := congrArg PrimitiveLine.b hh
    exact congrArg some (Subtype.ext (PrimitiveLine.ext ha hb ((level_zero a).trans (level_zero b).symm)))

theorem key_exists (x y : Point n) : ∃ d : Dir n, key d x = key d y := by
  by_cases h : exceptional x y
  · rcases h with h|h|h|h
    · exact ⟨some ⟨axisX,by simp [normals]⟩,by simp [key,axisX,PrimitiveLine.value,h]⟩
    · exact ⟨none,by simp [key,h]⟩
    · exact ⟨some ⟨diagonalPlus,by simp [normals]⟩,by simpa [key,diagonalPlus,PrimitiveLine.value] using h⟩
    · exact ⟨some ⟨diagonalMinus,by simp [normals]⟩,by
        simpa [key,diagonalMinus,PrimitiveLine.value,sub_eq_add_neg] using h⟩
  · obtain ⟨d,hd⟩ := pair_normal h
    exact ⟨some ⟨base d,mem_union_left _ (mem_image_of_mem base (mem_univ d))⟩,hd⟩

def joinDir (x y : Point n) : Dir n := (key_exists x y).choose

theorem joined (x y : Point n) : key (joinDir x y) x = key (joinDir x y) y :=
  (key_exists x y).choose_spec

theorem join_eq (h : x ≠ y) (hd : key d x = key d y) : joinDir x y = d :=
  key_unique h (joined x y) hd

theorem join_symm (x y : Point n) : joinDir x y = joinDir y x := by
  by_cases h : x = y
  · rw [h]
  · exact join_eq h (joined y x).symm

theorem key_collinear (h : key d x = key d y) (hz : key d x = key d z) :
    det x y z = 0 := by
  cases d with
  | none =>
    change (x.2.val:ℤ) = y.2.val at h
    change (x.2.val:ℤ) = z.2.val at hz
    simp [det,← h,← hz]
  | some a =>
    exact PrimitiveLine.collinear {a.val with level := a.val.value x} rfl h.symm hz.symm

theorem key_iff_collinear (h : x ≠ y) (hd : key d x = key d y) :
    key d x = key d z ↔ det x y z = 0 := by
  refine ⟨key_collinear hd,?_⟩
  intro ht
  cases d with
  | some a => exact third_on_line (different_snd h hd) ht (d := a.val) hd
  | none =>
    change (x.2.val:ℤ) = y.2.val at hd
    change (x.2.val:ℤ) = z.2.val
    have hx : (y.1.val:ℤ) - x.1.val ≠ 0 := fun hh =>
      h (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
    rw [det,← hd,sub_self,zero_mul,sub_zero] at ht
    exact (sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left hx)).symm

end
end RandomGrid.Scan
