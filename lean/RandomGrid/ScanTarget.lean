import RandomGrid.ScanCode
import RandomGrid.ScanVariance

/-! Trial mass and the two-sided size estimate of Section 3. -/
namespace RandomGrid.Scan
open Finset Real Coupling Filter Topology
noncomputable section

def inflation (n : ℕ) := 1+2/logN n^3
def target (n k : ℕ) := (k:ℝ)*inflation n

theorem inflation_limit : Tendsto inflation atTop (𝓝 1) := by
  have hh := (tendsto_const_nhds (x := (2:ℝ))).div_atTop
    (tendsto_pow_atTop (by decide : 3 ≠ 0) |>.comp logN_top)
  simpa only [add_zero,inflation] using hh.const_add 1

variable {n k : ℕ}

theorem target_eq (n k : ℕ) :
    target n k = (k:ℝ)+2*((k:ℝ)/logN n^3) := by
  unfold target inflation
  ring

theorem target_upper (n k : ℕ) (hl : 1 ≤ logN n) :
    target n k ≤ (k:ℝ)+2*k/logN n ∧ target n k ≤ 3*k := by
  have hp := zero_lt_one.trans_le hl
  have hu : logN n ≤ logN n^3 := le_self_pow₀ hl (by decide)
  have h := div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) k) hp hu
  have he : (k:ℝ)/logN n ≤ k := div_le_self (by positivity) hl
  rw [target_eq,mul_div_assoc]
  constructor <;> linarith

theorem Law.concentration (P : Law (grid n)) (hk : 0 < k) (hl : 0 < logN n)
    {D : ℝ} (hv : P.deviation (target n k) ≤ D*(k:ℝ)^2/logN n^12) :
    P.outlier (target n k) ((k:ℝ)/logN n^3) ≤ D/logN n^6 ∧ P.miss k ≤ D/logN n^6 := by
  have hs : 0 < (k:ℝ)/logN n^3 := by positivity
  have he : P.deviation (target n k) / ((k:ℝ)/logN n^3)^2 ≤ D/logN n^6 := by
    refine (div_le_div_of_nonneg_right hv (sq_nonneg _)).trans_eq ?_
    field_simp
    ring
  exact ⟨(P.outlier_le hs).trans he,(P.miss_le hs (by rw [target_eq]; linarith)).trans he⟩

theorem Law.good_size (P : Law (grid n)) (hk : 0 < k) (hl : 0 < logN n)
    {D : ℝ} (hv : P.deviation (target n k) ≤ D*(k:ℝ)^2/logN n^12) :
    (∑ X ∈ outputs (grid n), if X.card < k ∨ (k:ℝ)+3*k/logN n^3 < X.card
      then P.p X else 0) ≤ D/logN n^6 := by
  refine le_trans ?_ (P.concentration hk hl hv).1
  apply sum_le_sum
  intro X hx
  split
  next h =>
    have he : (k:ℝ)/logN n^3 ≤ |(X.card:ℝ)-target n k| := by
      rw [target_eq]
      rcases h with h|h
      · have hu : (X.card:ℝ) < k := by exact_mod_cast h
        have hs : 0 ≤ (k:ℝ)/logN n^3 := by positivity
        exact le_trans (by linarith) (neg_le_abs _)
      · rw [mul_div_assoc] at h
        exact le_trans (by linarith) (le_abs_self _)
    rw [if_pos he]
  next =>
    split
    · exact P.nn X hx
    · exact le_rfl

end
end RandomGrid.Scan
