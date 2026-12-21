import RandomGrid.Prepare
import RandomGrid.GlobalStop
import RandomGrid.ScorePath

/-! Reduction of the first moment to the tilted retirement probability. -/
namespace RandomGrid.Scan.Params
open Real Finset Filter
noncomputable section
open scoped Classical
variable {n : ℕ} {c : Params n}

def tilted (c : Params n) (x : Point n) (A : State n → Prop) :=
  c.expect (fun s => if A s then s.Z x else 0)

def Retirement : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ c : Params n, c.Prepared → ∀ x,
    c.tilted x (fun s => c.T ≤ s.Z x) ≤ 1/logN n^16

theorem tilted_stop :
    ∀ᶠ n : ℕ in atTop, ∀ c : Params n, c.Prepared → ∀ x,
      c.tilted x (fun s => ¬c.safe s) ≤ 1/logN n^16 := by
  filter_upwards [global_stop,eventually_polylog 20 16] with n hstop hN
  intro c h x
  have hn := h.pos
  have hl := h.log_pos
  have hu := mul_le_mul_of_nonneg_left (hstop c h.toTuning)
    (by positivity : 0 ≤ 2*(n:ℝ))
  unfold chance expect at hu
  rw [← Process.run_mul] at hu
  refine le_trans (Process.run_mono ?_) (hu.trans ?_)
  · intro s hs
    split
    · rw [mul_one]
      exact ((c.reached_final hs).weight_bounds x).2.trans (by linarith [h.cap])
    · rw [mul_zero]
  · rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    have hh : (n:ℝ)^2 ≤ (n:ℝ)^6 := pow_le_pow_right₀ (by exact_mod_cast hn) (by decide)
    linarith [mul_le_mul_of_nonneg_right hN (Nat.cast_nonneg (α := ℝ) n)]

theorem hit_loss (c : Params n) (x : Point n) :
    (1-c.tilted x (fun s => ¬c.safe s)-c.tilted x (fun s => c.T ≤ s.Z x))*c.u x ≤
      c.expect (fun t => hit t x) := by
  rw [expected_hit,← c.weight_mean x,mul_comm]
  unfold tilted expect
  rw [← Process.run_sub,← Process.run_sub,← Process.run_mul]
  apply Process.run_mono
  intro t ht
  have hs := c.stable.terminal c.ready ht
  have hz := (hs.state.weight_bounds x).1
  have hu := c.nonneg x
  rcases hs.state.frozen_trial (hs.all_past x) with he|⟨he,hb⟩
  · rw [he]
    apply mul_le_mul_of_nonneg_left _ hu
    split_ifs <;> linarith
  · rw [he]
    apply mul_nonpos_of_nonneg_of_nonpos hu
    rcases hb with h|h <;> rw [if_pos h] <;> split <;> linarith

theorem Retirement.first (hr : Retirement) :
    ∀ᶠ n : ℕ in atTop, ∀ c : Params n, c.Prepared → ∀ x,
      (1-2/logN n^16)*c.u x ≤ c.expect (fun t => hit t x) ∧
      c.expect (fun t => hit t x) ≤ c.u x := by
  filter_upwards [hr,tilted_stop] with n h₁ h₂
  intro c h x
  refine ⟨le_trans (mul_le_mul_of_nonneg_right ?_ (c.nonneg x)) (c.hit_loss x),c.hit_upper x⟩
  rw [show 2/logN n^16 = 1/logN n^16+1/logN n^16 by ring]
  linarith [h₁ c h x,h₂ c h x]

theorem Retirement.mean (hr : Retirement) :
    ∀ᶠ n : ℕ in atTop, ∀ c : Params n, c.Prepared →
      (1-1/logN n^12)*(∑ x, c.u x) ≤ c.output.mean := by
  filter_upwards [hr.first] with n h
  intro c hc
  have hp := hc.log_pos
  have he : 2 ≤ logN n^4 := (show 2 ≤ logN n by linarith [hc.large]).trans
    (le_self_pow₀ (by linarith [hc.large]) (by decide))
  have ht : 2/logN n^16 ≤ 1/logN n^12 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_right he (pow_nonneg hp.le 12)]
  rw [mul_sum,mean_sum]
  exact sum_le_sum fun x _ => (mul_le_mul_of_nonneg_right (sub_le_sub_left ht _) (c.nonneg x)).trans
    (h c hc x).1

end
end RandomGrid.Scan.Params
