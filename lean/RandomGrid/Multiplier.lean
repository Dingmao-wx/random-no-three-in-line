import RandomGrid.Process

/-! One-step product estimates. "updates" counts future factors
receiving the common multiplier. "requests" counts current factors
requiring a success. The latter count is at most one. -/
namespace RandomGrid.Scan
open Real Finset
noncomputable section

def update (p : ℝ) (b : Bool) := if b then 0 else 1/(1-p)
def request (p : ℝ) (b : Bool) := if b then 1/p else 0
def joint (p : ℝ) (r a : ℕ) (b : Bool) := update p b ^ r * request p b ^ a
def charge (p : ℝ) (r : ℕ) := 2*p*r*((r:ℝ)-1)

variable {p : ℝ} {a r : ℕ}

theorem update_nn (hp : p ∈ Set.Icc (0:ℝ) (1/2)) (b : Bool) : 0 ≤ update p b := by
  unfold update
  split
  · exact le_rfl
  · exact div_nonneg zero_le_one (by linarith [hp.2])

theorem request_nn (hp : 0 ≤ p) (b : Bool) : 0 ≤ request p b := by
  unfold request
  split
  · exact div_nonneg zero_le_one hp
  · exact le_rfl

theorem charge_nn (hp : 0 ≤ p) (r : ℕ) : 0 ≤ charge p r := by
  cases r with
  | zero => simp [charge]
  | succ r =>
    simp only [charge,Nat.cast_succ,add_sub_cancel_right]
    positivity

theorem inverse_failure (hp : p ∈ Set.Icc (0:ℝ) (1/2)) :
    1/(1-p) ≤ exp (2*p) := by
  have hu : 0 < 1-p := by linarith [hp.2]
  refine le_trans ?_ (add_one_le_exp (2*p))
  rw [div_le_iff₀ hu]
  nlinarith [hp.1,hp.2]

theorem charge_bound (hp : p ∈ Set.Icc (0:ℝ) (1/2)) (r : ℕ) :
    (1/(1-p))^r ≤ exp (charge p (r+1)) := by
  refine (pow_le_pow_left₀ (div_nonneg zero_le_one (by linarith [hp.2]))
    (inverse_failure hp) r).trans ?_
  rw [← exp_nat_mul,exp_le_exp,charge,Nat.cast_succ,add_sub_cancel_right]
  have h := mul_nonneg hp.1 (sq_nonneg (r:ℝ))
  linarith

theorem joint_bound (hp : p ∈ Set.Icc (0:ℝ) (1/2)) (r : ℕ) (ha : a ≤ 1) :
    (1-p)*joint p r a false + p*joint p r a true ≤ exp (charge p r) := by
  have h : 0 < 1-p := by linarith [hp.2]
  have he := one_le_exp (charge_nn hp.1 r)
  interval_cases a
  · cases r with
    | zero => simpa [joint] using he
    | succ r =>
      simp only [joint,update,Bool.false_eq_true,if_false,if_true,pow_zero,mul_one,
        zero_pow (Nat.succ_ne_zero _),mul_zero,add_zero]
      rw [pow_succ',← mul_assoc,mul_one_div_cancel h.ne',one_mul]
      exact charge_bound hp r
  · cases r with
    | zero =>
      by_cases h₀ : p = 0
      · simpa [joint,request,h₀] using (show 0 ≤ exp (charge p 0) from (exp_pos _).le)
      · simpa [joint,request,mul_inv_cancel₀ h₀] using he
    | succ r =>
      simp [joint,request,update,(exp_pos _).le]

end
end RandomGrid.Scan
