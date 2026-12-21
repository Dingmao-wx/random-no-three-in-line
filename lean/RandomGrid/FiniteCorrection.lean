import RandomGrid.GridInputs

/-! Finite-population correction for the fixed-size expectation in (12). -/
namespace RandomGrid
open Finset Real Filter Topology Coupling
noncomputable section

theorem choose_lower {N b k : ℕ} (hb : b ≤ N) (hk : k ≤ b) (u : ℝ)
    (hu : 0 ≤ u) (ht : N*u ≤ (b:ℝ)-k) (j : ℕ) (hj : j ≤ k) :
    (N.choose j:ℝ) * u^j ≤ b.choose j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hjb : j ≤ b := by omega
    have hjN : j ≤ N := by omega
    have h₁ : (b.choose (j+1) : ℝ) * (j+1 : ℝ) = b.choose j * ((b-j : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq b j
    have h₂ : (N.choose (j+1) : ℝ) * (j+1 : ℝ) = N.choose j * ((N-j : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq N j
    have hstep : ((N-j : ℕ) : ℝ)*u ≤ ((b-j : ℕ) : ℝ) := by
      rw [Nat.cast_sub hjb, Nat.cast_sub hjN]
      have hle : (j:ℝ) ≤ k := by exact_mod_cast Nat.le_of_succ_le hj
      linarith [mul_nonneg (Nat.cast_nonneg j : (0:ℝ) ≤ j) hu]
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < j+1 by positivity)
    rw [h₁, pow_succ, mul_right_comm _ _ ((j:ℝ)+1), h₂]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul (ih (by omega)) hstep
      (by positivity) (by positivity))

theorem exp_lower_factor {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/2) :
    exp (-(2*t)) ≤ 1-t := by
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (2*t)) (by linarith : 0 ≤ 1-t)
  nlinarith

theorem finite_correction {N b k : ℕ} (hb : b ≤ N) (hp : 0 < b) (hk : 2*k ≤ b) :
    ((b:ℝ)/N)^k * exp (-(2*(k:ℝ)^2/b)) ≤ (b.choose k:ℝ) / N.choose k ∧
    (b.choose k:ℝ) / N.choose k ≤ ((b:ℝ)/N)^k := by
  have hkb : k ≤ b := by omega
  have hN : (0:ℝ) < N := by exact_mod_cast hp.trans_le hb
  have hb' : (0:ℝ) < b := by exact_mod_cast hp
  have hC : (0:ℝ) < N.choose k := by exact_mod_cast Nat.choose_pos (hkb.trans hb)
  refine ⟨?_, (div_le_iff₀ hC).mpr (by rw [mul_comm]; exact choose_ratio hb (hp.trans_le hb) k hkb)⟩
  have hh : (k:ℝ)/b ≤ 1/2 := by
    have h₂ : 2*(k:ℝ) ≤ b := by exact_mod_cast hk
    exact (div_le_iff₀ hb').mpr (by linarith)
  let u := (b:ℝ)/N * exp (-(2*((k:ℝ)/b)))
  have hu : N*u ≤ (b:ℝ)-k := by
    unfold u
    rw [← mul_assoc,mul_div_cancel₀ _ hN.ne']
    refine (mul_le_mul_of_nonneg_left (exp_lower_factor (by positivity) hh) hb'.le).trans ?_
    rw [mul_sub,mul_one,mul_div_cancel₀ _ hb'.ne']
  have hu' : u^k = ((b:ℝ)/N)^k * exp (-(2*(k:ℝ)^2/b)) := by
    unfold u
    rw [mul_pow, ← exp_nat_mul]
    congr 2
    ring
  rw [← hu', le_div_iff₀ hC, mul_comm]
  exact choose_lower hb hkb u (by unfold u; positivity) hu k le_rfl

theorem log_correction {N b k : ℕ} (hb : b ≤ N) (hp : 0 < b) (hk : 2*k ≤ b) :
    |log ((b.choose k:ℝ) / N.choose k) - (k:ℝ) * log ((b:ℝ) / N)| ≤ 2*(k:ℝ)^2/b := by
  obtain ⟨hl,hu⟩ := finite_correction hb hp hk
  have hn : 0 < N := hp.trans_le hb
  have ha : (0:ℝ) < ((b:ℝ)/N)^k := by positivity
  have hd := mul_pos ha (exp_pos (-(2*(k:ℝ)^2/b)))
  have he := log_le_log hd hl
  have hf := log_le_log (hd.trans_le hl) hu
  rw [log_mul ha.ne' (exp_pos _).ne',log_exp,log_pow] at he
  rw [log_pow] at hf
  rw [abs_le]
  exact ⟨by linarith,(sub_nonpos.mpr hf).trans (by positivity)⟩

end
end RandomGrid
