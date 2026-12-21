import RandomGrid.Factors

/-! Each simultaneous update consumes either the off-line allowance
Q or the allowance P of the joining line. -/
namespace RandomGrid.Scan.Params
open Finset Real
noncomputable section
open scoped Classical
variable {n : ℕ} {c : Params n} {s : State n} {x y i : Point n}

def both (m : Point n → Mode n) (x y : Point n) : Prop :=
  m x ≠ .without (joinDir x y) ∧ m y ≠ .without (joinDir x y)

def credit (c : Params n) (m : Point n → Mode n) (s : State n) (x y : Point n) :=
  2*c.ρ - s.Q x y +
    if both m x y then c.limit (joinDir x y) x - s.P (joinDir x y) x else 0

theorem Reached.credit_nn (hs : c.Reached s) (m : Point n → Mode n) (x y : Point n) :
    0 ≤ c.credit m s x y := by
  refine add_nonneg (sub_nonneg.mpr (hs.Q_cap x y)) ?_
  split
  · exact sub_nonneg.mpr (hs.P_cap _ _)
  · exact le_rfl

theorem Reached.witness (hs : c.Reached s) (h : c.changes s i x) :
    c.marked s x i := by
  obtain ⟨j,hj,he⟩ := h.2.2
  exact Or.inr ⟨j,hj,fun hh => h.2.1.1 (hh ▸ hs.wins_past hj),he⟩

theorem shared_update {m : Point n → Mode n} (hs : c.Reached s) (hne : x ≠ y)
    (hx : c.updating i s x (m x)) (hy : c.updating i s y (m y)) :
    c.exposed s x y i ∨ (both m x y ∧ key (joinDir x y) i = key (joinDir x y) x) := by
  by_cases h : det x y i = 0
  · have hd := (key_iff_collinear hne (joined x y)).mpr h
    have he := join_eq hx.1.1 hd
    have hf := join_eq hy.1.1 ((joined x y).symm.trans hd)
    exact Or.inr ⟨⟨he ▸ hx.2,hf ▸ hy.2⟩,hd.symm⟩
  · exact Or.inl ⟨h,hs.witness hx.1,hs.witness hy.1⟩

theorem Reached.spending (hs : c.Reached s) (m : Point n → Mode n) (i : Point n)
    (b : Bool) (hne : x ≠ y) :
    c.credit m (c.next i s b) x y +
      (if c.updating i s x (m x) ∧ c.updating i s y (m y) then c.probability i s else 0) ≤
      c.credit m s x y := by
  have hp := (c.probability_cap i s).1
  have he : c.updating i s x (m x) ∧ c.updating i s y (m y) →
      c.exposed s x y i ∨ (both m x y ∧ key (joinDir x y) i = key (joinDir x y) x) :=
    fun h => shared_update hs hne h.1 h.2
  simp only [credit,next]
  split_ifs <;> first | linarith | tauto

end
end RandomGrid.Scan.Params
