import RandomGrid.Centres

/-! The grid-line length bound used by the scan. Points on a primitive
line occupy distinct height-sized bins in the transverse coordinate. -/
namespace RandomGrid.PrimitiveLine
open Finset Coupling
noncomputable section
variable {n : ℕ}

def height (d : PrimitiveLine) := max d.a.natAbs d.b.natAbs
def points (n : ℕ) (d : PrimitiveLine) :=
  (grid n).filter fun x => d.value x = d.level

theorem height_pos (d : PrimitiveLine) : 0 < d.height := by
  have ha := d.pos
  unfold height
  omega

theorem bin_eq {a b : ℕ} {d : ℤ} (hd : 0 < d.natAbs)
    (hc : d ∣ (a:ℤ)-b) (he : a/d.natAbs = b/d.natAbs) : a = b := by
  have hl := Nat.div_mul_le_self a d.natAbs
  have hu := Nat.lt_div_mul_add (a := a) hd
  rw [he] at hl hu
  have hl' := Nat.div_mul_le_self b d.natAbs
  have hu' := Nat.lt_div_mul_add (a := b) hd
  have h := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hc (by omega)
  omega

theorem cap_by_coordinate (d : PrimitiveLine) (n : ℕ) (f : Point n → Fin n) (a : ℤ)
    (ha : a.natAbs = d.height)
    (hf : ∀ x ∈ points n d, ∀ y ∈ points n d,
      a ∣ ((f x).val:ℤ)-(f y).val ∧ ((f x).val = (f y).val → x = y)) :
    (points n d).card ≤ n / d.height + 1 := by
  rw [← card_range (n / d.height + 1)]
  apply card_le_card_of_injOn (fun x => (f x).val / d.height)
  · intro x _
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (f x).isLt.le))
  · intro x hx y hy he
    have hh := hf x hx y hy
    apply hh.2
    exact bin_eq (ha.symm ▸ d.height_pos) hh.1 (by rw [ha]; exact he)

theorem point_cap (n : ℕ) (d : PrimitiveLine) :
    (points n d).card ≤ n / d.height + 1 := by
  have hdiff (x : Point n) (hx : x ∈ points n d) (y : Point n) (hy : y ∈ points n d) :
      d.a*((x.1.val:ℤ)-y.1.val) = -(d.b*((x.2.val:ℤ)-y.2.val)) := by
    have he := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    unfold value at he
    linarith
  rcases le_total d.b.natAbs d.a.natAbs with ha|hb
  · apply d.cap_by_coordinate n Prod.snd d.a (max_eq_left ha).symm
    intro x hx y hy
    have he := hdiff x hx y hy
    constructor
    · apply d.cop.dvd_of_dvd_mul_left
      exact dvd_neg.mp (he ▸ dvd_mul_right _ _)
    · intro h
      change x.2.val = y.2.val at h
      rw [h,sub_self,mul_zero,neg_zero] at he
      have hh := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left d.pos.ne')
      exact Prod.ext (Fin.ext (by exact_mod_cast hh)) (Fin.ext h)
  · apply d.cap_by_coordinate n Prod.fst d.b (max_eq_right hb).symm
    intro x hx y hy
    have he := hdiff x hx y hy
    constructor
    · apply d.cop.symm.dvd_of_dvd_mul_left
      rw [he]
      exact dvd_neg.mpr (dvd_mul_right _ _)
    · intro h
      change x.1.val = y.1.val at h
      have hp := d.pos
      have hne : d.b ≠ 0 := by omega
      rw [h,sub_self,mul_zero,eq_neg_iff_add_eq_zero,zero_add] at he
      have hh := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hne)
      exact Prod.ext (Fin.ext h) (Fin.ext (by exact_mod_cast hh))

theorem point_cap_real (n : ℕ) (d : PrimitiveLine) (hn : d.height ≤ n) :
    ((points n d).card:ℝ) ≤ 2*n/(d.height:ℝ) := by
  have hp : (0:ℝ) < d.height := by exact_mod_cast d.height_pos
  rw [le_div_iff₀ hp]
  have h : (points n d).card * d.height ≤ 2*n := by
    refine (Nat.mul_le_mul_right d.height (point_cap n d)).trans ?_
    rw [Nat.add_mul,one_mul]
    have hh := Nat.div_mul_le_self n d.height
    omega
  exact_mod_cast h

theorem labelled_height {h j : ℕ} (hj : 0 < j) (hh : j < h) (hc : h.Coprime j)
    (swap minus : Bool) (t : ℤ) : (labelled hj hh hc swap minus t).height = h := by
  cases swap <;> cases minus <;> simp [labelled,height,hh.le]

end
end RandomGrid.PrimitiveLine
