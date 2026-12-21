import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Jensen and subadditivity in the fractional moment expansion (8). -/
namespace RandomGrid
open Finset
variable {ι : Type*} {θ : ℝ}

theorem fractional_sum (s : Finset ι) (z : ι → ℝ)
    (hz : ∀ i ∈ s, 0 ≤ z i) (hp : 0 < θ) (hu : θ ≤ 1) :
    (∑ i ∈ s, z i) ^ θ ≤ ∑ i ∈ s, z i ^ θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hp.ne']
  | @insert a s ha ih =>
    have h₁ := hz a (mem_insert_self _ _)
    have h₂ : ∀ i ∈ s, 0 ≤ z i := fun i hi => hz i (mem_insert_of_mem hi)
    have h₃ := sum_nonneg h₂
    have aux := NNReal.rpow_add_le_add_rpow (⟨z a, h₁⟩) (⟨∑ i ∈ s, z i, h₃⟩) hp.le hu
    rw [sum_insert ha, sum_insert ha]
    apply le_trans _ (add_le_add le_rfl (ih h₂))
    simpa only [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_rpow] using aux

theorem fractional_jensen (s : Finset ι) (w z : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i = 1)
    (hz : ∀ i ∈ s, 0 ≤ z i) (hp : 0 < θ) (hu : θ ≤ 1) :
    ∑ i ∈ s, w i * z i ^ θ ≤ (∑ i ∈ s, w i * z i) ^ θ := by
  have hi : 1 ≤ θ⁻¹ := (one_le_inv₀ hp).mpr hu
  have h := Real.rpow_arith_mean_le_arith_mean_rpow s w (fun i => z i ^ θ) hw hs
    (fun i hi => Real.rpow_nonneg (hz i hi) _) hi
  have he : (∑ i ∈ s, w i * (z i ^ θ) ^ θ⁻¹) = ∑ i ∈ s, w i * z i := by
    apply sum_congr rfl
    intro i hi
    rw [Real.rpow_rpow_inv (hz i hi) hp.ne']
  rw [he] at h
  have hn : 0 ≤ ∑ i ∈ s, w i * z i ^ θ :=
    sum_nonneg fun i hi => mul_nonneg (hw i hi) (Real.rpow_nonneg (hz i hi) _)
  have hm := Real.rpow_le_rpow (Real.rpow_nonneg hn _) h hp.le
  rwa [Real.rpow_inv_rpow hn hp.ne'] at hm

/-- Sub-probability form. Handles an event of mass zero and any common
upper bound a on the mass and a*b on the unnormalised first moment. -/
theorem conditional_fractional (s : Finset ι) (w z : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hz : ∀ i ∈ s, 0 ≤ z i)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hm : ∑ i ∈ s, w i ≤ a) (he : ∑ i ∈ s, w i * z i ≤ a * b)
    (hp : 0 < θ) (hu : θ ≤ 1) :
    ∑ i ∈ s, w i * z i ^ θ ≤ a * b ^ θ := by
  let m := ∑ i ∈ s, w i
  have hm0 : 0 ≤ m := sum_nonneg hw
  have hab := mul_nonneg ha (Real.rpow_nonneg hb θ)
  rcases hm0.eq_or_lt with hz0 | hmpos
  · have hw0 := (sum_eq_zero_iff_of_nonneg hw).mp hz0.symm
    rw [sum_eq_zero (fun i hi => by rw [hw0 i hi, zero_mul])]
    exact hab
  have hma : m ≤ a := hm
  have h1 : 1 ≤ a / m := (one_le_div hmpos).mpr hma
  have hsum : ∑ i ∈ s, w i / m = 1 := by
    simp only [div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ hmpos.ne'
  have haux := fractional_jensen s (fun i => w i / m) z
    (fun i hi => div_nonneg (hw i hi) hmpos.le) hsum hz hp hu
  simp only [div_mul_eq_mul_div] at haux
  simp only [div_eq_mul_inv, ← sum_mul] at haux
  have hn := sum_nonneg (s := s) (fun i hi => mul_nonneg (hw i hi) (hz i hi))
  have hdiv : (∑ i ∈ s, w i * z i ^ θ) / m ≤ (a / m) * b ^ θ := by
    calc
      _ ≤ ((∑ i ∈ s, w i * z i) / m) ^ θ := by simpa only [div_eq_mul_inv] using haux
      _ ≤ (a / m * b) ^ θ := by
        apply Real.rpow_le_rpow (div_nonneg hn hmpos.le) _ hp.le
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right he hmpos.le
      _ ≤ _ := by
        rw [Real.mul_rpow (div_nonneg ha hmpos.le) hb]
        exact mul_le_mul_of_nonneg_right
          (by simpa using Real.rpow_le_rpow_of_exponent_le h1 hu)
          (Real.rpow_nonneg hb _)
  rw [div_mul_eq_mul_div] at hdiv
  exact (div_le_div_iff_of_pos_right hmpos).mp hdiv

end RandomGrid
