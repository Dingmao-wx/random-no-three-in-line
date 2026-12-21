import RandomGrid.LoadSum
import RandomGrid.TiltedRisk

/-! Parameters for which only the retirement estimate is needed.
The common threshold n/(log n)^32 is admissible once the maximum
site mass is at most 1/(2n). -/
namespace RandomGrid.Scan.Params
open Finset Real
noncomputable section
variable {n : ℕ} {c : Params n}

structure Prepared (c : Params n) : Prop extends c.Tuning where
  cap : c.T ≤ n
  high : 3*logN n/4 ≤ log c.T
  risk_le : ∀ x, risk scanRank c.u x ≤ logN n/1000

theorem threshold_log (hn : 0 < n) (hl : 20 ≤ logN n) (hN : logN n^128 ≤ n) :
    3*logN n/4 ≤ log ((n:ℝ)/logN n^32) := by
  have hp : 0 < logN n := by linarith
  have hh := log_le_log (by positivity) hN
  rw [log_pow] at hh
  rw [log_div (by positivity) (by positivity),log_pow]
  change 3*logN n/4 ≤ logN n - _
  change _ ≤ logN n at hh
  norm_num at *
  linarith

theorem prepare {u : Point n → ℝ} {t : ℝ}
    (hn : 0 < n) (hl : 20 ≤ logN n) (hN : logN n^128 ≤ n)
    (ht0 : 0 ≤ t) (ht0' : t ≤ 1/1000)
    (hu : ∀ x, 0 ≤ u x) (hb : ∀ x, u x ≤ t/n) :
    ∃ c : Params n, c.Prepared ∧ c.u = u := by
  have hp : 0 < logN n := by linarith
  have h₁ : 1 ≤ logN n := by linarith
  have hpow (a : ℕ) (ha : 0 < a) : 20 ≤ logN n^a :=
    hl.trans (le_self_pow₀ h₁ ha.ne')
  have hT := threshold_log hn hl hN
  have hu' (x : Point n) : u x ≤ (1/2)/(n:ℝ) :=
    (hb x).trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  let c : Params n := {
    u := u
    β := 1/logN n^32
    τ := 1/logN n^12
    ρ := 1/logN n^30
    T := n/logN n^32
    E := ⌈logN n^3⌉₊
    nonneg := hu
    threshold := by
      by_contra! he
      have hh := log_le_log (by positivity) he
      rw [log_one] at hh
      linarith
    trial_cap := by
      intro i
      refine (mul_le_mul_of_nonneg_right (hu' i) (by positivity : 0 ≤ (n:ℝ)/logN n^32)).trans ?_
      rw [div_mul_div_comm,mul_comm (1/2 : ℝ),mul_div_mul_left _ _ (by positivity : (n:ℝ) ≠ 0)]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    beta := ⟨by positivity,by
      rw [div_le_iff₀ (by positivity)]
      linarith [hpow 32 (by decide)]⟩
    tau := by positivity
    rho := div_le_div_of_nonneg_left zero_le_one (by positivity)
      (pow_le_pow_right₀ h₁ (by decide))
    load := by
      intro d x
      have hd : 1 ≤ (ht d:ℝ) := by exact_mod_cast ht_pos d
      have hh := (load_bound ht0 hb d x).trans (div_le_self (by positivity) hd)
      have hτ : 1/logN n^12 ≤ 1/20 := div_le_div_of_nonneg_left zero_le_one
        (by norm_num) (hpow 12 (by decide))
      linarith }
  refine ⟨c,⟨⟨hn,hl,rfl,rfl,rfl,rfl,hu'⟩,div_le_self (by positivity)
    (one_le_pow₀ h₁),hT,?_⟩,rfl⟩
  intro x
  refine (risk_bound ht0 hu hb scanRank x).trans ?_
  have he := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht0 ht0' 2)
    (show 0 ≤ logN n+1 by positivity)
  linarith

end
end RandomGrid.Scan.Params
