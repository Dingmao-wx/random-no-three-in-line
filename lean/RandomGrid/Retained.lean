import RandomGrid.Discard
import RandomGrid.LineMass

/-! Retained weights, bad pairs and the symmetrized coefficient.
The union of the two directed bad events is used to avoid division on
zero-probability branches. -/
namespace RandomGrid.Tagged
open Finset Real Coupling
noncomputable section
variable {n : ℕ} {q η P : ℝ}

def factor (q : ℝ) (x : Letter n) := if isRed x then q^(-(1/3:ℝ)) else 1

def retain (p : Letter n → ℝ) (q P : ℝ) (x : Letter n) :=
  if p x ≤ P then p x * factor q x else 0

theorem factor_range (hq : 1 < q) (x : Letter n) : 0 ≤ factor q x ∧ factor q x ≤ 1 := by
  unfold factor
  split
  · exact ⟨Real.rpow_nonneg (zero_le_one.trans hq.le) _,
      Real.rpow_le_one_of_one_le_of_nonpos hq.le (by norm_num)⟩
  · exact ⟨zero_le_one,le_rfl⟩

theorem factor_cube (hq : 1 < q) (x : Letter n) :
    q * factor q x ^ 3 = coeff isRed q x := by
  have hp := zero_lt_one.trans hq
  unfold factor coeff
  split
  · rw [rpow_neg hp.le,inv_pow,cube_root_cube hp,mul_inv_cancel₀ hp.ne']
  · ring

theorem coefficient_bound (hq : 1 < q) (x y z : Letter n) :
    3*q*(factor q x*factor q y*factor q z) ≤
    coeff isRed q x + coeff isRed q y + coeff isRed q z := by
  rw [← factor_cube hq,← factor_cube hq,← factor_cube hq]
  have hh := tag_geometric (factor_range hq x).1 (factor_range hq y).1 (factor_range hq z).1
  linarith only [mul_le_mul_of_nonneg_left hh (zero_le_one.trans hq.le)]

theorem retain_range {p : Letter n → ℝ} (hq : 1 < q) (hP : 0 ≤ P)
    {x : Letter n} (hp : 0 ≤ p x) :
    0 ≤ retain p q P x ∧ retain p q P x ≤ p x ∧ retain p q P x ≤ P := by
  have hh := mul_le_of_le_one_right hp (factor_range hq x).2
  unfold retain
  split
  next he => exact ⟨mul_nonneg hp (factor_range hq x).1,hh,hh.trans he⟩
  next => exact ⟨le_rfl,hp,hP⟩

theorem site_cap (s : Finset (Letter n)) {p : Letter n → ℝ} (hq : 1 < q) (hP : 0 ≤ P)
    (hp : ∀ x ∈ s, 0 ≤ p x) (x : Letter n) :
    ∑ y ∈ s with x.1 = y.1, retain p q P y ≤ 2*P := by
  let T := s.filter fun y => x.1 = y.1
  have ht : T.card ≤ 2 := by
    have hh : T ⊆ {(x.1,true),(x.1,false)} := by
      rintro ⟨y,b⟩ hy
      have he : x.1 = y := (mem_filter.mp hy).2
      cases b <;> simp [he]
    exact (card_le_card hh).trans (by simp)
  refine (sum_le_card_nsmul T (retain p q P) P (fun y hy =>
    (retain_range hq hP (hp y (mem_filter.mp hy).1)).2.2)).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) hP

def broken {ι : Type*} (p : ι → ℝ) (K : ι → ι → ℝ) (η : ℝ) (x y : ι) :=
  bad p K η x y ∨ bad p K η y x

theorem broken_symm {ι : Type*} {p : ι → ℝ} {K : ι → ι → ℝ} {x y : ι} :
    broken p K η x y ↔ broken p K η y x := or_comm

theorem keep_conditional {ι : Type*} {p : ι → ℝ} {K : ι → ι → ℝ}
    {x y : ι} (hp : 0 ≤ p y) (hn : 0 ≤ K x y) (h : ¬ broken p K η x y) :
    (1-η)*p y ≤ K x y := by
  rcases hp.eq_or_lt with hz|hz
  · rwa [← hz,mul_zero]
  have he : K x y / p y ∈ Set.Icc (1-η) (1+η) :=
    Classical.byContradiction (fun hh => h (Or.inl ⟨hz,hh⟩))
  exact (le_div_iff₀ hz).mp he.1

theorem broken_weight (s : Finset (Letter n)) (p : Letter n → ℝ)
    (K : Letter n → Letter n → ℝ) (H : Step s p K) (hq : 1 < q)
    (hP : 0 ≤ P) (he : 0 < η) (hu : η < 1) :
    offCost η * Line.badMass s (retain p q P) Prod.fst (broken p K η) ≤
      2 * increment s p (fun _ => 1) K := by
  classical
  let W := fun x y => if bad p K η x y then p x * p y else 0
  have hw (x : Letter n) (hx : x ∈ s) (y : Letter n) (hy : y ∈ s) : 0 ≤ W x y := by
    unfold W
    split
    · exact mul_nonneg (H.nn x hx) (H.nn y hy)
    · exact le_rfl
  have hh : Line.badMass s (retain p q P) Prod.fst (broken p K η) ≤
      ∑ x ∈ s, ∑ y ∈ s, (W x y + W y x) := by
    apply sum_le_sum
    intro x hx
    apply sum_le_sum
    intro y hy
    have hrx := retain_range hq hP (H.nn x hx)
    have hry := retain_range hq hP (H.nn y hy)
    split
    next hb =>
      refine (mul_le_mul hrx.2.1 hry.2.1 hry.1 (H.nn x hx)).trans ?_
      rcases hb.2 with h|h
      · exact le_add_of_le_of_nonneg (by simp [W,h]) (hw y hy x hx)
      · exact le_add_of_nonneg_of_le (hw x hx y hy) (by simp [W,h,mul_comm])
    next => exact add_nonneg (hw _ hx _ hy) (hw _ hy _ hx)
  simp only [sum_add_distrib] at hh
  have hv : (∑ x ∈ s, ∑ y ∈ s, W y x) = ∑ x ∈ s, ∑ y ∈ s, W x y := sum_comm
  rw [hv] at hh
  have hb := H.bad_cost he hu
  simp only [sum_filter] at hb
  unfold W at hh
  linarith only [hb,mul_le_mul_of_nonneg_left hh (offCost_pos he hu).le]

end
end RandomGrid.Tagged
