import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Two cutoff inequality in Section 6. No discretisation of the real levels. -/
open Finset
namespace Conditioning.GridCurve
noncomputable section
variable {I : Type*}

def firstMoment (s : Finset I) (w x : I → ℝ) := ∑ i ∈ s, w i * x i
def secondMoment (s : Finset I) (w x : I → ℝ) :=
  ∑ i ∈ s, ∑ j ∈ s, w i * w j * min (x i) (x j)

theorem first_shift (s : Finset I) (w x : I → ℝ) (c : ℝ) :
    firstMoment s w (fun i => x i - c) =
      firstMoment s w x - (∑ i ∈ s, w i) * c := by
  simp only [firstMoment, mul_sub, sum_sub_distrib, sum_mul]

theorem second_shift (s : Finset I) (w x : I → ℝ) (c : ℝ) :
    secondMoment s w (fun i => x i - c) =
      secondMoment s w x - (∑ i ∈ s, w i)^2 * c := by
  have he (u v : ℝ) : min (u-c) (v-c) = min u v - c := by
    rcases le_total u v with h | h
    · rw [min_eq_left h, min_eq_left (sub_le_sub_right h _)]
    · rw [min_eq_right h, min_eq_right (sub_le_sub_right h _)]
  unfold secondMoment
  simp_rw [he, mul_sub, sum_sub_distrib]
  rw [sq, sum_mul, sum_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [mul_sum, sum_mul]

theorem drop_term [DecidableEq I] {s : Finset I} {i : I} (hi : i ∈ s)
    {f : I → ℝ} (hz : f i = 0) : ∑ j ∈ s.erase i, f j = ∑ j ∈ s, f j := by
  simpa only [hz,zero_add] using add_sum_erase s f hi

theorem drop_zero [DecidableEq I] {s : Finset I} {i : I} (hi : i ∈ s)
    (w x : I → ℝ) (hz : x i = 0) (hx : ∀ j ∈ s, 0 ≤ x j) :
    firstMoment (s.erase i) w x = firstMoment s w x ∧
    secondMoment (s.erase i) w x = secondMoment s w x := by
  constructor
  · unfold firstMoment
    exact drop_term hi (by simp [hz])
  unfold secondMoment
  have h (j : I) (hj : j ∈ s) : ∑ k ∈ s.erase i, w j * w k * min (x j) (x k) =
      ∑ k ∈ s, w j * w k * min (x j) (x k) :=
    drop_term hi (by simp [hz,min_eq_right (hx j hj)])
  rw [sum_congr rfl (fun j hj => h j (mem_of_mem_erase hj))]
  apply drop_term hi
  apply sum_eq_zero
  intro j hj
  rw [hz,min_eq_left (hx j hj),mul_zero]

/-- A signed minimum-kernel estimate. The scalar t is arbitrary. -/
theorem minimum_energy (s : Finset I) (w x : I → ℝ) (a t : ℝ) (ha : 0 ≤ a)
    (hx : ∀ i ∈ s, x i ∈ Set.Icc (0:ℝ) a) :
    0 ≤ secondMoment s w x - 2*t*firstMoment s w x + a*t^2 := by
  classical
  induction s using Finset.strongInductionOn generalizing x a with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | h
    · subst s
      simpa [firstMoment,secondMoment] using mul_nonneg ha (sq_nonneg t)
    obtain ⟨i,hi,hmin⟩ := exists_min_image s x h
    have lo (j : I) (hj : j ∈ s) : 0 ≤ x j - x i := sub_nonneg.mpr (hmin j hj)
    have hrec := ih (s.erase i) (erase_ssubset hi) (fun j => x j - x i) (a - x i)
      (sub_nonneg.mpr (hx i hi).2) (fun j hj =>
        ⟨lo j (mem_of_mem_erase hj), sub_le_sub_right (hx j (mem_of_mem_erase hj)).2 _⟩)
    obtain ⟨hf,hs⟩ := drop_zero hi w (fun j => x j - x i) (sub_self _) lo
    rw [hf,hs,first_shift,second_shift] at hrec
    linarith only [hrec, mul_nonneg (hx i hi).1 (sq_nonneg ((∑ j ∈ s, w j) - t))]

theorem bridge (s : Finset I) (w x : I → ℝ)
    (hx : ∀ i ∈ s, x i ∈ Set.Icc (0:ℝ) (1/2)) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i*w j*(min (x i) (x j) - 2*x i*x j) := by
  have he : ∑ i ∈ s, ∑ j ∈ s, w i*w j*(min (x i) (x j) - 2*x i*x j) =
      secondMoment s w x - 2*(firstMoment s w x)^2 := by
    unfold firstMoment secondMoment
    rw [sq, sum_mul, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [he]
  linarith only [minimum_energy s w x (1/2) (2*firstMoment s w x) (by norm_num) hx]

def radius (x : ℝ) := min x (1-x)
def direction (x : ℝ) : ℝ := if x ≤ 1/2 then 1 else -1
def kernel (x y : ℝ) : ℝ := min x y + (if 1 < x+y then 1 else 0)

theorem radius_range {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) 1) :
    radius x ∈ Set.Icc (0:ℝ) (1/2) := by
  unfold radius
  exact ⟨le_min h.1 (sub_nonneg.mpr h.2), min_le_iff.mpr (by rcases le_total x (1/2) with k|k <;> first | exact Or.inl k | exact Or.inr (by linarith))⟩

theorem folded_ordered {x y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 1)
    (h : x ≤ y) :
    direction x * direction y * (min (radius x) (radius y) - 2*radius x*radius y)
      ≤ kernel x y - 2*x*y := by
  unfold direction radius kernel
  rw [min_eq_left h]
  by_cases h1 : x ≤ 1/2
  · rw [if_pos h1,min_eq_left (by linarith : x ≤ 1-x)]
    by_cases h2 : y ≤ 1/2
    · rw [if_pos h2,min_eq_left (by linarith : y ≤ 1-y),min_eq_left h,
        if_neg (by linarith : ¬1 < x+y)]
      linarith
    rw [if_neg h2,min_eq_right (by linarith : 1-y ≤ y)]
    by_cases h3 : 1 < x + y
    · rw [if_pos h3,min_eq_right (by linarith : 1-y ≤ x)]
      linarith [hy.2]
    · rw [if_neg h3,min_eq_left (by linarith : x ≤ 1-y)]
      linarith
  · rw [if_neg h1,if_neg (by linarith : ¬y ≤ 1/2),
      min_eq_right (by linarith : 1-x ≤ x),min_eq_right (by linarith : 1-y ≤ y),
      min_eq_right (by linarith : 1-y ≤ 1-x),if_pos (by linarith : 1 < x+y)]
    linarith [hy.2]

theorem folded {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    direction x * direction y * (min (radius x) (radius y) - 2*radius x*radius y)
      ≤ kernel x y - 2*x*y := by
  rcases le_total x y with h | h
  · exact folded_ordered hy h
  have ht := folded_ordered hx h
  unfold kernel at ht ⊢
  rw [min_comm (radius y), min_comm y, add_comm y] at ht
  linarith only [ht]

theorem product_sum (s : Finset I) (a x : I → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, a i * a j * (kernel (x i) (x j) - 2*x i*x j) =
      (∑ i ∈ s, ∑ j ∈ s, a i * a j * kernel (x i) (x j)) -
      2*(∑ i ∈ s, a i * x i)^2 := by
  rw [sq, sum_mul, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring

/-- Lemma 6.1 with arbitrary real charges and the strict short-line cutoff. -/
theorem two_cutoffs (s : Finset I) (a x : I → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hx : ∀ i ∈ s, x i ∈ Set.Icc (0:ℝ) 1) :
    (∑ i ∈ s, a i * x i)^2 ≤
      (1/2:ℝ) * ∑ i ∈ s, ∑ j ∈ s, a i * a j *
        (min (x i) (x j) + (if 1 < x i + x j then 1 else 0)) := by
  have h : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, a i * a j *
      (kernel (x i) (x j) - 2*x i*x j) := by
    refine (bridge s (fun i => a i * direction (x i))
      (fun i => radius (x i)) (fun i hi => radius_range (hx i hi))).trans ?_
    apply sum_le_sum
    intro i hi
    apply sum_le_sum
    intro j hj
    exact le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_left (folded (hx i hi) (hx j hj)) (mul_nonneg (ha i hi) (ha j hj)))
  rw [product_sum] at h
  unfold kernel at h
  linarith only [h]

/-- The finite dual inequality, in the form used for each density cell. -/
theorem linear_cell {cap x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) cap) (g t : ℝ) :
    t*x - cap * max (t-g) 0 ≤ g*x := by
  rcases le_total (t-g) 0 with h | h
  · rw [max_eq_right h,mul_zero,sub_zero]
    exact mul_le_mul_of_nonneg_right (sub_nonpos.mp h) hx.1
  · rw [max_eq_left h]
    linarith [mul_le_mul_of_nonneg_right hx.2 h]

theorem square_dual {b : ℝ} (hb : 0 < b) (x p : ℝ) :
    p*x - p^2/(2*b) ≤ b*x^2/2 := by
  rw [sub_le_comm, le_div_iff₀ (by positivity)]
  linarith [sq_nonneg (p-b*x)]

theorem cap_optimal (s : Finset I) (u x : I → ℝ) (t : ℝ)
    (ht : 0 ≤ t) (hu : ∀ i ∈ s, x i ≤ u i)
    (hm : ∑ i ∈ s, min t (u i) ≤ ∑ i ∈ s, x i) :
    ∑ i ∈ s, (min t (u i))^2 ≤ ∑ i ∈ s, x i ^ 2 := by
  have h (i : I) (hi : i ∈ s) :
      (min t (u i))^2 + 2*t*(x i - min t (u i)) ≤ x i ^ 2 := by
    rcases le_total t (u i) with h | h
    · rw [min_eq_left h]
      nlinarith [sq_nonneg (t-x i)]
    · rw [min_eq_right h]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hu i hi)),sq_nonneg (u i-x i)]
  have hh := sum_le_sum h
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib] at hh
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr hm))) hh

end
end Conditioning.GridCurve
