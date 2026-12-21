import RandomGrid.Retained

/-! Symmetrize the directed blocking terms over the cyclic orders.
The three rotations suffice, since the tag coefficient only depends on
the last site. -/
namespace RandomGrid.Tagged
open Finset Real Coupling
noncomputable section
variable {n : ℕ} {q η P : ℝ}

theorem star_cycle {x y z : Letter n} (h : star x y z) : star y z x := by
  obtain ⟨hxy,hxz,hyz,he⟩ := h
  refine ⟨hyz,Ne.symm hxy,Ne.symm hxz,?_⟩
  exact Eq.trans (by unfold det; ring : det y.1 z.1 x.1 = det x.1 y.1 z.1) he

def directed (p : Letter n → ℝ) (K : Letter n → Letter n → ℝ) (q : ℝ)
    (x y z : Letter n) := p x * ((K x y * K x z * coeff isRed q z) * indicator y z x)

def keptTriple (p : Letter n → ℝ) (K : Letter n → Letter n → ℝ) (q P η : ℝ)
    (x y z : Letter n) :=
  indicator y z x * Line.triple (retain p q P) Prod.fst (broken p K η) x y z

variable {p : Letter n → ℝ} {K : Letter n → Letter n → ℝ}
    {x y z : Letter n}

theorem directed_nn (hq : 1 < q) (hp : ∀ x, 0 ≤ p x) (hK : ∀ x y, 0 ≤ K x y)
    (x y z : Letter n) : 0 ≤ directed p K q x y z := by
  have hc : 0 ≤ coeff isRed q z := by unfold coeff; split <;> linarith
  have hi : 0 ≤ indicator y z x := by unfold indicator; split <;> norm_num
  exact mul_nonneg (hp _) (mul_nonneg (mul_nonneg (mul_nonneg (hK _ _) (hK _ _)) hc) hi)

theorem directed_lower (hq : 1 < q) (hp : ∀ x, 0 ≤ p x) (hK : ∀ x y, 0 ≤ K x y)
    (hu : η < 1) (hs : star x y z) (hxy : ¬ broken p K η x y) (hxz : ¬ broken p K η x z) :
    (1-η)^2 * (p x*p y*p z) * coeff isRed q z ≤ directed p K q x y z := by
  classical
  have hc : 0 ≤ coeff isRed q z := by unfold coeff; split <;> linarith
  have hm := mul_le_mul (keep_conditional (hp y) (hK x y) hxy)
    (keep_conditional (hp z) (hK x z) hxz) (mul_nonneg (sub_nonneg.mpr hu.le) (hp z)) (hK x y)
  rw [directed,indicator,if_pos hs]
  linarith only [mul_le_mul_of_nonneg_left hm (mul_nonneg (hp x) hc)]

theorem cyclic_lower (hq : 1 < q) (hp : ∀ x, 0 ≤ p x) (hK : ∀ x y, 0 ≤ K x y)
    (hu : η < 1) (P : ℝ) (x y z : Letter n) :
    3 * (q * (1-η)^2 * keptTriple p K q P η x y z) ≤
    directed p K q x y z + directed p K q y z x + directed p K q z x y := by
  classical
  have hn := add_nonneg (add_nonneg (directed_nn hq hp hK x y z)
    (directed_nn hq hp hK y z x)) (directed_nn hq hp hK z x y)
  by_cases hs : star x y z
  · rw [keptTriple,indicator,if_pos hs,one_mul,Line.triple]
    split
    next h =>
      have hxy := h.1.2
      have hxz := h.2.1.2
      have hyz := h.2.2.2
      have h₁ := directed_lower hq hp hK hu hs hxy hxz
      have h₂ := directed_lower hq hp hK hu (star_cycle hs) hyz (mt broken_symm.mp hxy)
      have h₃ := directed_lower hq hp hK hu (star_cycle (star_cycle hs))
        (mt broken_symm.mp hxz) (mt broken_symm.mp hyz)
      by_cases hh : p x ≤ P ∧ p y ≤ P ∧ p z ≤ P
      · simp only [retain,if_pos hh.1,if_pos hh.2.1,if_pos hh.2.2]
        have hc := mul_le_mul_of_nonneg_left (coefficient_bound hq x y z)
          (mul_nonneg (sq_nonneg (1-η)) (mul_nonneg (mul_nonneg (hp x) (hp y)) (hp z)))
        linarith only [hc,h₁,h₂,h₃]
      · have hz : retain p q P x * retain p q P y * retain p q P z = 0 := by
          by_cases h₁ : p x ≤ P
          · by_cases h₂ : p y ≤ P
            · have h₃ : ¬p z ≤ P := fun h => hh ⟨h₁,h₂,h⟩
              simp [retain,h₃]
            · simp [retain,h₂]
          · simp [retain,h₁]
        simpa only [hz,mul_zero] using hn
    next => simpa only [mul_zero] using hn
  · simpa only [keptTriple,indicator,if_neg hs,zero_mul,mul_zero] using hn

theorem rotate_sum {ι : Type*} (s : Finset ι) (f : ι → ι → ι → ℝ) :
    (∑ x ∈ s, ∑ y ∈ s, ∑ z ∈ s, f y z x) = ∑ x ∈ s, ∑ y ∈ s, ∑ z ∈ s, f x y z := by
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_comm)

def retainedMass (s : Finset (Letter n)) (p : Letter n → ℝ)
    (K : Letter n → Letter n → ℝ) (q P η : ℝ) :=
  ∑ x ∈ s, ∑ y ∈ s, ∑ z ∈ s, keptTriple p K q P η x y z

theorem symmetrize (hq : 1 < q) (hp : ∀ x, 0 ≤ p x) (hK : ∀ x y, 0 ≤ K x y)
    (hu : η < 1) (P : ℝ) (s : Finset (Letter n)) :
    q * (1-η)^2 * retainedMass s p K q P η ≤
      ∑ y ∈ s, ∑ z ∈ s, ∑ x ∈ s, directed p K q x y z := by
  let f := directed p K q
  have h₁ := rotate_sum s f
  have h₂ := rotate_sum s (fun x y z => f y z x)
  have h := sum_le_sum (s := s) fun x _ => sum_le_sum (s := s) fun y _ =>
    sum_le_sum (s := s) fun z _ => cyclic_lower hq hp hK hu P x y z
  simp only [sum_add_distrib,← mul_sum] at h
  unfold retainedMass
  unfold f at h₁ h₂
  linarith only [h,h₁,h₂]

end
end RandomGrid.Tagged
