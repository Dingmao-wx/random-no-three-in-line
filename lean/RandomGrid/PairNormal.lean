import RandomGrid.FullWindow
import RandomGrid.Row

/-! Recover a normal in the full window from an arbitrary pair not
on an axis or a diagonal. -/
namespace RandomGrid.Directions
open Finset
noncomputable section

variable {n : ℕ}

theorem realize_normal {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (h : p ≠ q) (hc : p.Coprime q) (hu : p ≤ n) (hv : q ≤ n) (m : Bool) :
    ∃ d : Normal n 0, (base d).a = p ∧ (base d).b = (if m then -1 else 1) * (q:ℤ) := by
  have hn := hp.trans_le hu
  rcases lt_or_gt_of_ne h with h'|h'
  · exact ⟨((true,m),⟨(q,p),(full_window hn).mpr ⟨hp,h',hc.symm,hv⟩⟩),rfl,rfl⟩
  · exact ⟨((false,m),⟨(p,q),(full_window hn).mpr ⟨hq,h',hc,hu⟩⟩),rfl,rfl⟩

theorem normal_of_delta {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hd : a.natAbs ≠ b.natAbs) (hu : a.natAbs ≤ n) (hv : b.natAbs ≤ n) :
    ∃ d : Normal n 0, (base d).a * a + (base d).b * b = 0 := by
  let r := b.natAbs.gcd a.natAbs
  let p := b.natAbs/r
  let q := a.natAbs/r
  have hr : 0 < r := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hb)
  have h₁ : r*p = b.natAbs := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have h₂ : r*q = a.natAbs := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hp : 0 < p := by by_contra! he; rw [Nat.eq_zero_of_le_zero he,mul_zero] at h₁; omega
  have hq : 0 < q := by by_contra! he; rw [Nat.eq_zero_of_le_zero he,mul_zero] at h₂; omega
  have hne : p ≠ q := fun he => hd (h₂.symm.trans ((congrArg (r*·) he.symm).trans h₁))
  have H := realize_normal hp hq hne (Nat.coprime_div_gcd_div_gcd hr)
    (Nat.div_le_self _ _ |>.trans hv) (Nat.div_le_self _ _ |>.trans hu)
  have he : |(p:ℤ)*a| = |(q:ℤ)*b| := by
    rw [abs_mul,abs_mul,abs_of_nonneg (Int.natCast_nonneg p),abs_of_nonneg (Int.natCast_nonneg q),
      ← Int.natCast_natAbs,← Int.natCast_natAbs,← h₁,← h₂]
    push_cast
    ring
  rcases abs_eq_abs.mp he with he|he
  · obtain ⟨d,h₃,h₄⟩ := H true
    refine ⟨d,?_⟩
    simp only [h₃,h₄,if_true,neg_one_mul,neg_mul,one_mul,he,add_neg_cancel]
  · obtain ⟨d,h₃,h₄⟩ := H false
    refine ⟨d,?_⟩
    simp [h₃,h₄,he]

def exceptional (x y : Point n) : Prop :=
  x.1 = y.1 ∨ x.2 = y.2 ∨
  (x.1.val:ℤ)+x.2.val = (y.1.val:ℤ)+y.2.val ∨
  (x.1.val:ℤ)-x.2.val = (y.1.val:ℤ)-y.2.val

theorem pair_normal {x y : Point n} (h : ¬ exceptional x y) :
    ∃ d : Normal n 0, (base d).value x = (base d).value y := by
  unfold exceptional at h
  obtain ⟨d,hd⟩ := normal_of_delta (n := n)
    (a := (x.1.val:ℤ)-y.1.val) (b := (x.2.val:ℤ)-y.2.val)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨d,?_⟩
  unfold PrimitiveLine.value
  linarith

theorem third_on_line {x y z : Point n} (hy : x.2 ≠ y.2) (hd : det x y z = 0)
    {d : PrimitiveLine} (h : d.value x = d.value y) : d.value x = d.value z := by
  unfold PrimitiveLine.value at h ⊢
  unfold det at hd
  apply mul_left_cancel₀ (show (y.2.val:ℤ)-x.2.val ≠ 0 by omega)
  linear_combination d.a * hd + ((z.2.val:ℤ)-x.2.val) * h

theorem ordinary_line {x y z : Point n} (h : ¬ exceptional x y) (hd : det x y z = 0) :
    ∃ i ∈ indices n 0, x ∈ lineSites i.1 i.2 ∧ y ∈ lineSites i.1 i.2 ∧
      z ∈ lineSites i.1 i.2 := by
  obtain ⟨d,he⟩ := pair_normal h
  have hz := third_on_line (fun hh => h (Or.inr (Or.inl hh))) hd he
  obtain ⟨k,hk,ht,_⟩ := site_index d x
  refine ⟨⟨d,k⟩,mem_sigma.mpr ⟨mem_univ _,hk⟩,?_⟩
  simp only [lineSites,mem_filter,mem_univ,true_and]
  exact ⟨ht.symm,he.symm.trans ht.symm,hz.symm.trans ht.symm⟩

end
end RandomGrid.Directions
