import RandomGrid.PairNormal

/-! Elementary exceptional-direction cost. Only 4n sites are needed
in the union of the two axes and two diagonals through any site. -/
namespace RandomGrid.Directions
open Finset
noncomputable section
open scoped Classical
variable {n : ℕ}

def cross (x : Point n) := univ.filter (exceptional x)

theorem cross_card (x : Point n) : (cross x).card ≤ 4*n := by
  let s := univ.filter (fun y : Point n => x.1 = y.1)
  let t := univ.filter (fun y : Point n => x.2 = y.2)
  let u := univ.filter (fun y : Point n => (x.1.val:ℤ)+x.2.val = (y.1.val:ℤ)+y.2.val)
  let v := univ.filter (fun y : Point n => (x.1.val:ℤ)-x.2.val = (y.1.val:ℤ)-y.2.val)
  have he : cross x = s ∪ (t ∪ (u ∪ v)) := by
    ext y
    simp [cross,exceptional,s,t,u,v]
  have cap (A : Finset (Point n)) (f : Point n → Fin n) (h : Set.InjOn f ↑A) : A.card ≤ n := by
    simpa using card_le_card_of_injOn f (t := univ) (fun _ _ => mem_univ _) h
  have hs : s.card ≤ n := by
    apply cap _ Prod.snd
    intro y hy z hz h
    exact Prod.ext (Eq.trans (mem_filter.mp hy).2.symm (mem_filter.mp hz).2) h
  have ht : t.card ≤ n := by
    apply cap _ Prod.fst
    intro y hy z hz h
    exact Prod.ext h (Eq.trans (mem_filter.mp hy).2.symm (mem_filter.mp hz).2)
  have hu : u.card ≤ n := by
    apply cap _ Prod.fst
    intro y hy z hz h
    have hy' := (mem_filter.mp hy).2
    have hz' := (mem_filter.mp hz).2
    exact Prod.ext h (Fin.ext (by omega))
  have hv : v.card ≤ n := by
    apply cap _ Prod.fst
    intro y hy z hz h
    have hy' := (mem_filter.mp hy).2
    have hz' := (mem_filter.mp hz).2
    exact Prod.ext h (Fin.ext (by omega))
  rw [he]
  have := card_union_le s (t ∪ (u ∪ v))
  have := card_union_le t (u ∪ v)
  have := card_union_le u v
  omega

def omitted (w : Point n → ℝ) (x y z : Point n) :=
  if exceptional x y then if exceptional x z then w x*w y*w z else 0 else 0

theorem omitted_cost {w : Point n → ℝ} {C : ℝ} (hn : 0 < n) (hc : 0 < C)
    (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1) (hC : ∀ x, w x ≤ C/(n:ℝ)^2) :
    (∑ x, ∑ y, ∑ z, omitted w x y z) ≤ (4*C/(n:ℝ))^2 := by
  have hu (x : Point n) : ∑ y ∈ cross x, w y ≤ 4*C/(n:ℝ) := by
    refine (sum_le_sum (s := cross x) (fun y _ => hC y)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    have h : ((cross x).card:ℝ) ≤ 4*(n:ℝ) := by exact_mod_cast cross_card x
    exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ C/(n:ℝ)^2)).trans_eq
      (by field_simp; ring)
  refine (sum_le_sum (g := fun x => w x*(4*C/(n:ℝ))^2) ?_).trans ?_
  · intro x _
    have he : ∑ y, ∑ z, omitted w x y z = w x*(∑ y ∈ cross x, w y)^2 := by
      rw [sq,← mul_assoc,mul_sum _ _ (w x),sum_mul]
      simp only [mul_sum,cross,sum_filter,omitted,← ite_sum_zero,mul_ite,mul_zero]
    rw [he]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg (fun y _ => hw y)) (hu x) 2) (hw x)
  · rw [← sum_mul,hs,one_mul]

end
end RandomGrid.Directions
