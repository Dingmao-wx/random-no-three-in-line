import RandomGrid.HeightSum
import RandomGrid.JoinDirection
import RandomGrid.ScanRisk

/-! Deterministic line and site risk estimates for the scan. -/
namespace RandomGrid.Scan
open Finset Real Directions
noncomputable section

variable {n : ℕ} {u : Point n → ℝ} {C : ℝ}

def lineLoad (u : Point n → ℝ) (d : Dir n) (x : Point n) :=
  ∑ y ∈ through d x, u y

theorem load_nn (hu : ∀ y, 0 ≤ u y) (d : Dir n) (x : Point n) : 0 ≤ lineLoad u d x :=
  sum_nonneg fun _ _ => hu _

theorem load_bound (hc : 0 ≤ C) (hu : ∀ y, u y ≤ C/(n:ℝ))
    (d : Dir n) (x : Point n) : lineLoad u d x ≤ 2*C/(ht d:ℝ) := by
  refine (sum_le_card_nsmul _ _ _ (fun y _ => hu y)).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (through_card d x)
    (by positivity : 0 ≤ C/(n:ℝ))).trans_eq ?_
  have hn := Nat.zero_lt_of_lt x.1.isLt
  have hh := ht_pos d
  field_simp
  ring

theorem common_through (hu : ∀ y, 0 ≤ u y) (r : Point n → ℕ) (x j i : Point n) :
    pairRisk r u x j i ≤ ∑ d : Dir n,
      if key d j = key d x then if key d i = key d x then u j*u i else 0 else 0 := by
  have ht (d : Dir n) : 0 ≤
      if key d j = key d x then if key d i = key d x then u j*u i else 0 else 0 := by
    split_ifs <;> first | exact mul_nonneg (hu j) (hu i) | exact le_rfl
  rw [pairRisk]
  split
  next he =>
    have hj : j ≠ i := fun h => he.1.ne (congrArg r h)
    have hx := (key_iff_collinear hj (joined j i)).mpr he.2.2
    refine le_trans ?_ (single_le_sum (fun d _ => ht d) (mem_univ (joinDir j i)))
    rw [if_pos hx,if_pos ((joined j i).symm.trans hx)]
  next => exact sum_nonneg fun d _ => ht d

theorem risk_load (hu : ∀ y, 0 ≤ u y) (r : Point n → ℕ) (x : Point n) :
    risk r u x ≤ ∑ d : Dir n, (lineLoad u d x)^2 := by
  refine (sum_le_sum (fun j _ => sum_le_sum (fun i _ => common_through hu r x j i))).trans_eq ?_
  let g := fun j i (d : Dir n) =>
    if key d j = key d x then if key d i = key d x then u j*u i else 0 else 0
  have he (j : Point n) : (∑ i, ∑ d, g j i d) = ∑ d, ∑ i, g j i d := sum_comm
  change (∑ j, ∑ i, ∑ d, g j i d) = _
  simp_rw [he]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [lineLoad,sq,sum_mul]
  simp only [g,through,sum_filter,← ite_sum_zero,mul_sum,mul_ite,mul_zero]

theorem risk_bound (hc : 0 ≤ C) (hu : ∀ y, 0 ≤ u y) (hw : ∀ y, u y ≤ C/(n:ℝ))
    (r : Point n → ℕ) (x : Point n) :
    risk r u x ≤ 36*C^2*(logN n+1) := by
  have hn := Nat.zero_lt_of_lt x.1.isLt
  have hh := harmonic_dirs n n hn
  rw [full_short hn] at hh
  have he := mul_le_mul_of_nonneg_left hh (sq_nonneg (2*C))
  rw [mul_sum] at he
  refine (risk_load hu r x).trans ((le_trans (sum_le_sum ?_) he).trans_eq (by ring))
  intro d _
  exact (pow_le_pow_left₀ (load_nn hu d x) (load_bound hc hw d x) 2).trans_eq
    (by rw [div_pow,mul_one_div])

end
end RandomGrid.Scan
