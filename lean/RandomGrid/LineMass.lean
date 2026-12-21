import RandomGrid.Line
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Counting the admissible mass on a projection line. Multiple tags
may share a site. Their combined retained weight is at most 2P. -/
namespace RandomGrid
open Finset
noncomputable section
namespace Line
variable {ι V : Type*} [DecidableEq V]
    (s : Finset ι) (w : ι → ℝ) (site : ι → V) (bad : ι → ι → Prop)

def badMass : ℝ := by
  classical
  exact ∑ x ∈ s, ∑ y ∈ s,
    if site x ≠ site y ∧ bad x y then w x * w y else 0

def allowed (x y : ι) := site x ≠ site y ∧ ¬ bad x y

def rejected (x y : ι) : ℝ := by
  classical
  exact if allowed site bad x y then 0 else w x * w y

def triple (x y z : ι) : ℝ := by
  classical
  exact if allowed site bad x y ∧ allowed site bad x z ∧ allowed site bad y z
    then w x * w y * w z else 0

def available := ∑ x ∈ s, ∑ y ∈ s, ∑ z ∈ s, triple w site bad x y z

theorem rejected_bound {P : ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (hm : ∀ x ∈ s, ∑ y ∈ s with site x = site y, w y ≤ 2*P) :
    (∑ x ∈ s, ∑ y ∈ s, rejected w site bad x y) ≤
      2*P*(∑ x ∈ s, w x) + badMass s w site bad := by
  classical
  unfold badMass
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  rw [mul_comm (2*P)]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (hm x hx) (hw x hx)) le_rfl)
  rw [sum_filter,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro y _
  by_cases hs : site x = site y
  · simp [rejected,allowed,hs]
  · by_cases hb : bad x y <;> simp [rejected,allowed,hs,hb]

theorem available_bound {P : ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (hm : ∀ x ∈ s, ∑ y ∈ s with site x = site y, w y ≤ 2*P) :
    let S := ∑ x ∈ s, w x
    S^3 - 6*P*S^2 - 3*S*badMass s w site bad ≤ available s w site bad := by
  classical
  let S := ∑ x ∈ s, w x
  let E := ∑ x ∈ s, ∑ y ∈ s, rejected w site bad x y
  have hn : 0 ≤ S := sum_nonneg hw
  have he : E ≤ 2*P*S + badMass s w site bad := rejected_bound s w site bad hw hm
  have hp : S^3 ≤ available s w site bad + E*S + E*S + S*E := by
    have ha : S^3 = ∑ x ∈ s, ∑ y ∈ s, ∑ z ∈ s, w x*w y*w z := by
      unfold S
      rw [pow_succ,pow_two]
      simp only [← mul_sum,← sum_mul]
    have hb : E*S = ∑ x ∈ s, ∑ y ∈ s, ∑ z ∈ s, rejected w site bad x y*w z := by
      unfold E S
      simp only [← mul_sum,← sum_mul]
    have hc : E*S = ∑ x ∈ s, ∑ y ∈ s, ∑ z ∈ s, rejected w site bad x z*w y := by
      rw [hb]
      exact sum_congr rfl (fun x _ => sum_comm)
    have hd : S*E = ∑ x ∈ s, ∑ y ∈ s, ∑ z ∈ s, w x*rejected w site bad y z := by
      unfold E S
      simp only [← mul_sum,← sum_mul]
    rw [ha,hd,congrArg (fun u => available s w site bad + u) hb,hc]
    unfold available
    simp only [← sum_add_distrib]
    apply sum_le_sum
    intro x hx
    apply sum_le_sum
    intro y hy
    apply sum_le_sum
    intro z hz
    have hnn := mul_nonneg (mul_nonneg (hw x hx) (hw y hy)) (hw z hz)
    by_cases ha' : allowed site bad x y <;> by_cases hb' : allowed site bad x z <;>
      by_cases hc' : allowed site bad y z <;>
      simp [triple,rejected,ha',hb',hc'] <;> linarith only [hnn]
  change S^3 - 6*P*S^2 - 3*S*badMass s w site bad ≤ _
  linarith only [hp,mul_le_mul_of_nonneg_left he hn]

theorem projection_line {P u : ℝ} (hp : 0 ≤ P) (hu : 0 ≤ u)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hm : ∀ x ∈ s, ∑ y ∈ s with site x = site y, w y ≤ 2*P) :
    3*u^2*(∑ x ∈ s, w x) - 2*u^3 - 144*(2*P*u^2 + u*badMass s w site bad)
      ≤ available s w site bad := by
  classical
  apply line_truncation (sum_nonneg hw) hp _ hu _ (available_bound s w site bad hw hm)
  · unfold badMass
    apply sum_nonneg
    intro x hx
    apply sum_nonneg
    intro y hy
    split
    · exact mul_nonneg (hw x hx) (hw y hy)
    · exact le_rfl
  · unfold available
    apply sum_nonneg
    intro x hx
    apply sum_nonneg
    intro y hy
    apply sum_nonneg
    intro z hz
    unfold triple
    split
    · exact mul_nonneg (mul_nonneg (hw x hx) (hw y hy)) (hw z hz)
    · exact le_rfl

end Line
end
end RandomGrid
