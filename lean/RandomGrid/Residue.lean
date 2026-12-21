import RandomGrid.NormalIndex

/-! For any translated level, solvability in the dependent coordinate
is exactly one congruence condition on the free coordinate. -/
namespace RandomGrid.Directions
open Finset
noncomputable section

theorem residue_of_coprime {a b : ℤ} {h : ℕ} (hp : 0 < h) (ha : a.natAbs = h)
    (hc : IsCoprime a b) (c : ℤ) :
    ∃ r : ℕ, r < h ∧ ∀ w : ℕ, (∃ t : ℤ, a*t+b*w = c) ↔ w % h = r := by
  obtain ⟨u,v,hu⟩ := hc
  let q := v*c
  let r := (q % (h:ℤ)).toNat
  have hq : (r:ℤ) = q % (h:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hr : r < h := by
    have he := Int.emod_lt_of_pos q (show (0:ℤ) < h by omega)
    omega
  have hd : a ∣ q-(r:ℤ) := by
    rw [← Int.natAbs_dvd,ha]
    exact Int.dvd_sub_of_emod_eq hq.symm
  have he : a*(u*c)+b*q = c := by
    unfold q
    linear_combination c * hu
  have hc' : IsCoprime a b := ⟨u,v,hu⟩
  have hf : ∀ w : ℕ, w % h = r ↔ a ∣ (w:ℤ)-r := by
    intro w
    rw [← Int.natAbs_dvd,ha,← Nat.modEq_iff_dvd]
    change _ ↔ r % h = w % h
    rw [Nat.mod_eq_of_lt hr,eq_comm]
  refine ⟨r,hr,fun w => ?_⟩
  rw [hf]
  constructor
  · rintro ⟨t,ht⟩
    have h : a ∣ (w:ℤ)-q := by
      apply hc'.dvd_of_dvd_mul_left
      exact ⟨u*c-t,by linear_combination ht - he⟩
    simpa using dvd_add h hd
  · intro h
    have hv : a ∣ (w:ℤ)-q := by simpa using dvd_sub h hd
    obtain ⟨k,hk⟩ := hv
    exact ⟨u*c-b*k,by linear_combination he + b * hk⟩

variable {n : ℕ} {δ : ℝ}

def major (d : Normal n δ) := if d.1.1 then (base d).b else (base d).a
def minor (d : Normal n δ) := if d.1.1 then (base d).a else (base d).b

theorem abs_major (d : Normal n δ) : (major d).natAbs = high d := by
  rcases d with ⟨⟨s,m⟩,p⟩
  cases s <;> cases m <;> simp [major,base,PrimitiveLine.labelled]

theorem major_ne (d : Normal n δ) : major d ≠ 0 := by
  have hp := high_pos d
  rw [← abs_major] at hp
  exact Int.natAbs_pos.mp hp

theorem cop_major (d : Normal n δ) : IsCoprime (major d) (minor d) := by
  unfold major minor
  split
  · exact (base d).cop.symm
  · exact (base d).cop

def solves (d : Normal n δ) (k : ℕ) (t w : ℤ) : Prop :=
  major d*t+minor d*w = start d+k

theorem line_residue (d : Normal n δ) (k : ℕ) :
    ∃ r : ℕ, r < high d ∧ ∀ w : ℕ, (∃ t : ℤ, solves d k t w) ↔ w % high d = r :=
  residue_of_coprime (high_pos d) (abs_major d) (cop_major d) _

end
end RandomGrid.Directions
