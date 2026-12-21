import RandomGrid.Centres

/-! The common divisor decomposition of the direction sum in (2). -/
namespace RandomGrid.Directions
open Finset Real
noncomputable section

def triangle (H : ℕ) :=
  (Icc 1 H ×ˢ Icc 1 H).filter (fun z : ℕ × ℕ => z.2 < z.1)
def primitive (H : ℕ) := (triangle H).filter (fun z => z.1.Coprime z.2)

theorem mem_triangle {H h j : ℕ} :
    (h,j) ∈ triangle H ↔ 0 < j ∧ j < h ∧ h ≤ H := by
  simp only [triangle,mem_filter,mem_product,mem_Icc]; omega

theorem mem_primitive {H h j : ℕ} :
    (h,j) ∈ primitive H ↔ (0 < j ∧ j < h ∧ h ≤ H) ∧ h.Coprime j := by
  rw [primitive,mem_filter,mem_triangle]

def term (F : ℝ → ℝ) (z : ℕ × ℕ) :=
  F (normalY z.1 z.2) / ((z.1:ℝ)+z.2)^2

def full (F : ℝ → ℝ) (H : ℕ) := ∑ z ∈ triangle H, term F z
def prim (F : ℝ → ℝ) (H : ℕ) := ∑ z ∈ primitive H, term F z

theorem term_mul (F : ℝ → ℝ) {r : ℕ} (hr : 0 < r) (h j : ℕ) :
    term F (r*h,r*j) = 1/(r:ℝ)^2 * term F (h,j) := by
  have hr' : (r:ℝ) ≠ 0 := by positivity
  simp only [term,normalY,Nat.cast_mul,← mul_add,mul_div_mul_left _ _ hr',mul_pow]
  rw [div_mul_eq_div_div,one_div,div_eq_mul_inv,div_eq_mul_inv]
  ring

theorem decompose (F : ℝ → ℝ) (H : ℕ) :
    full F H = ∑ r ∈ Icc 1 H, (1/(r:ℝ)^2) * prim F (H/r) := by
  symm
  simp only [prim,mul_sum]
  rw [sum_sigma',full]
  refine sum_bij (fun z _ => (z.1*z.2.1,z.1*z.2.2)) ?_ ?_ ?_ ?_
  · rintro ⟨r,h,j⟩ hz
    rw [mem_sigma,mem_Icc,mem_primitive] at hz
    obtain ⟨⟨hr,_⟩,⟨hj,hh,hh'⟩,_⟩ := hz
    exact mem_triangle.mpr ⟨Nat.mul_pos hr hj,(Nat.mul_lt_mul_left hr).mpr hh,
      by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hr).mp hh'⟩
  · rintro ⟨r,h,j⟩ hz ⟨s,u,v⟩ hy he
    rw [mem_sigma,mem_Icc,mem_primitive] at hz hy
    have hg := congrArg (fun z : ℕ × ℕ => z.1.gcd z.2) he
    simp only [Nat.gcd_mul_left,hz.2.2.gcd_eq_one,hy.2.2.gcd_eq_one,mul_one] at hg
    subst s
    have hr : 0 < r := hz.1.1
    simp only [Prod.mk.injEq,Nat.mul_right_inj hr.ne'] at he
    obtain ⟨rfl,rfl⟩ := he
    rfl
  · rintro ⟨h,j⟩ hz
    obtain ⟨hj,hh,hH⟩ := mem_triangle.mp hz
    have hh' : 0 < h := hj.trans hh
    let r := h.gcd j
    have hr : 0 < r := Nat.gcd_pos_of_pos_left _ hh'
    have h₁ : r*(h/r) = h := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have h₂ : r*(j/r) = j := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    refine ⟨⟨r,h/r,j/r⟩,?_,by simp only [h₁,h₂]⟩
    rw [mem_sigma,mem_Icc,mem_primitive]
    refine ⟨⟨hr,(Nat.gcd_le_left _ hh').trans hH⟩,⟨?_,?_,Nat.div_le_div_right hH⟩,
      Nat.coprime_div_gcd_div_gcd hr⟩
    · apply (Nat.mul_lt_mul_left hr).mp
      rwa [mul_zero,h₂]
    · apply (Nat.mul_lt_mul_left hr).mp
      rwa [h₂,h₁]
  · rintro ⟨r,h,j⟩ hz
    exact (term_mul F (mem_Icc.mp (mem_sigma.mp hz).1).1 h j).symm

end
end RandomGrid.Directions
