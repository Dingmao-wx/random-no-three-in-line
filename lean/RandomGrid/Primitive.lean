import RandomGrid.DirectionSum
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.LinearCombination

/-! Primitive integer projection lines. Orient the normal by making
the first coordinate positive. Labels are represented by a coordinate
swap and a choice of sign. The line level is in integer grid units. -/
namespace RandomGrid
open Finset Tagged Coupling
noncomputable section

@[ext] structure PrimitiveLine where
  a : ℤ
  b : ℤ
  level : ℤ
  pos : 0 < a
  cop : IsCoprime a b

namespace PrimitiveLine
variable {n : ℕ}

def value (d : PrimitiveLine) (x : Point n) := d.a * x.1.val + d.b * x.2.val

def sites (n : ℕ) (d : PrimitiveLine) :=
  (alphabet (grid n)).filter fun x => d.value x.1 = d.level

theorem collinear (d : PrimitiveLine) {x y z : Point n}
    (hx : d.value x = d.level) (hy : d.value y = d.level) (hz : d.value z = d.level) :
    det x y z = 0 := by
  apply (mul_eq_zero.mp (show d.a * det x y z = 0 from ?_)).resolve_left d.pos.ne'
  unfold value at hx hy hz
  unfold det
  linear_combination ((z.2.val:ℤ)-x.2.val) * hy -
    ((y.2.val:ℤ)-x.2.val) * hz + ((y.2.val:ℤ)-z.2.val) * hx

theorem unique (d e : PrimitiveLine) {x y : Point n} (h : x ≠ y)
    (hx : d.value x = d.level) (hy : d.value y = d.level)
    (hx' : e.value x = e.level) (hy' : e.value y = e.level) : d = e := by
  have hd : d.a*((x.1.val:ℤ)-y.1.val) + d.b*((x.2.val:ℤ)-y.2.val) = 0 := by
    unfold value at hx hy
    linarith
  have he : e.a*((x.1.val:ℤ)-y.1.val) + e.b*((x.2.val:ℤ)-y.2.val) = 0 := by
    unfold value at hx' hy'
    linarith
  have hn : (x.2.val:ℤ)-y.2.val ≠ 0 := by
    intro hh
    rw [hh,mul_zero,add_zero] at hd
    have h₁ := sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left d.pos.ne')
    exact h (Prod.ext (Fin.ext (by exact_mod_cast h₁)) (Fin.ext (by exact_mod_cast sub_eq_zero.mp hh)))
  have ht : d.a*e.b = e.a*d.b := by
    apply mul_right_cancel₀ hn
    linear_combination d.a * he - e.a * hd
  have ha : d.a = e.a := by
    apply Int.dvd_antisymm d.pos.le e.pos.le
    · exact d.cop.dvd_of_dvd_mul_right (ht ▸ dvd_mul_right d.a e.b)
    · exact e.cop.dvd_of_dvd_mul_right (ht.symm ▸ dvd_mul_right e.a d.b)
  have hb : d.b = e.b := by
    rw [← ha] at ht
    exact (mul_left_cancel₀ d.pos.ne' ht).symm
  apply PrimitiveLine.ext ha hb
  unfold value at hx hx'
  rw [ha,hb] at hx
  exact hx.symm.trans hx'

theorem family (n : ℕ) (I : Finset PrimitiveLine) :
    LineFamily I (sites n) (alphabet (grid n)) := by
  constructor
  · exact fun _ _ => filter_subset _ _
  · intro d _ x hx y hy z hz
    exact d.collinear (mem_filter.mp hx).2 (mem_filter.mp hy).2 (mem_filter.mp hz).2
  · intro d _ e _ x hx y hy hx' hy' hne
    exact d.unique e hne (mem_filter.mp hx).2 (mem_filter.mp hy).2
      (mem_filter.mp hx').2 (mem_filter.mp hy').2

def labelled {h j : ℕ} (hj : 0 < j) (hh : j < h) (hc : h.Coprime j)
    (swap minus : Bool) (t : ℤ) : PrimitiveLine where
  a := if swap then j else h
  b := (if minus then -1 else 1) * (if swap then (h:ℤ) else j)
  level := t
  pos := by split <;> omega
  cop := by
    have hp : IsCoprime (h:ℤ) (j:ℤ) := Nat.isCoprime_iff_coprime.mpr hc
    cases swap <;> cases minus <;> simp only [Bool.false_eq_true,if_false,if_true,
      one_mul,neg_one_mul] <;> first | exact hp | exact hp.symm | exact hp.neg_right | exact hp.symm.neg_right

end PrimitiveLine
end
end RandomGrid
