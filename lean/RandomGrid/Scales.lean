import RandomGrid.MomentWitness

/-! The actual scales of §1. All auxiliary estimates are eventual,
so the logarithms at the first two grid sizes impose no conditions. -/
namespace RandomGrid
open Real Filter Topology Finset Coupling
noncomputable section

def logN (n : ℕ) := log (n : ℝ)
def depth (p : ℕ → ℝ) (n : ℕ) := log (n * √(logN n) * p n)
def scale (p : ℕ → ℝ) (n : ℕ) := n * √(depth p n / logN n)
def speed (p : ℕ → ℝ) (n : ℕ) := scale p n * depth p n
def tilt (p : ℕ → ℝ) (α : ℝ) (n : ℕ) := p n * exp ((α-1)*depth p n)

structure Regime (p : ℕ → ℝ) : Prop where
  valid : ∀ᶠ n in atTop, 0 < p n ∧ p n ≤ 1
  grows : Tendsto (depth p) atTop atTop
  sparse : Tendsto (fun n => depth p n / logN n) atTop (𝓝 0)

theorem logN_top : Tendsto logN atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem grid_size (n : ℕ) : ((grid n).card : ℝ) = (n : ℝ)^2 := by
  simp [grid, Point, Fintype.card_prod, pow_two]

variable {p : ℕ → ℝ}

theorem Regime.prob (h : Regime p) : ∀ᶠ n in atTop, p n ∈ Set.Icc (0:ℝ) 1 := by
  filter_upwards [h.valid] with n hn using ⟨hn.1.le, hn.2⟩

theorem Regime.depth_exp (h : Regime p) :
    ∀ᶠ n in atTop, exp (depth p n) = n * √(logN n) * p n := by
  filter_upwards [h.valid, logN_top.eventually_gt_atTop 0, eventually_gt_atTop (0:ℕ)]
    with n hp hl hn
  have hp' := hp.1
  exact exp_log (by positivity)

theorem Regime.scale_lower (h : Regime p) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ) / logN n ≤ scale p n := by
  filter_upwards [logN_top.eventually_ge_atTop 1, h.grows.eventually_ge_atTop 1] with n hl hd
  have hl' : 0 < logN n := by linarith
  have hd' : 0 ≤ depth p n := by linarith
  have ht : (1 / logN n)^2 ≤ depth p n / logN n := by
    have he : 1 / logN n ≤ 1 := (div_le_one hl').mpr hl
    rw [pow_two]
    exact (mul_le_of_le_one_left (by positivity) he).trans (div_le_div_of_nonneg_right hd hl'.le)
  have he := sqrt_le_sqrt ht
  rw [sqrt_sq (by positivity)] at he
  unfold scale
  simpa only [mul_one_div] using mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n : (0:ℝ) ≤ n)

theorem Regime.scale_top (h : Regime p) : Tendsto (scale p) atTop atTop := by
  have hh := (tendsto_exp_div_pow_atTop 1).comp logN_top
  refine tendsto_atTop_mono' atTop ?_ hh
  filter_upwards [h.scale_lower, eventually_gt_atTop (0:ℕ)] with n hn hp
  simpa only [Function.comp_apply, logN, exp_log (by positivity : (0:ℝ)<n), pow_one] using hn

theorem Regime.speed_top (h : Regime p) : Tendsto (speed p) atTop atTop :=
  h.scale_top.atTop_mul_atTop₀ h.grows

theorem Regime.speed_over_log (h : Regime p) :
    Tendsto (fun n => speed p n / logN n) atTop atTop := by
  have hh := (tendsto_exp_div_pow_atTop 2).comp logN_top
  refine tendsto_atTop_mono' atTop ?_ hh
  filter_upwards [h.scale_lower, h.grows.eventually_ge_atTop 1,
    logN_top.eventually_gt_atTop 0, eventually_gt_atTop (0:ℕ)] with n hn hd hl hp
  have ht : (n:ℝ) / logN n ≤ speed p n := by
    exact hn.trans (le_mul_of_one_le_right ((div_nonneg (Nat.cast_nonneg _) hl.le).trans hn) hd)
  have he := div_le_div_of_nonneg_right ht hl.le
  rw [← div_mul_eq_div_div, ← pow_two] at he
  simpa only [Function.comp_apply, logN, exp_log (by positivity : (0:ℝ)<n)] using he

theorem Regime.mean_size (h : Regime p) :
    ∀ᶠ n in atTop, (grid n).card * p n = scale p n * exp (depth p n) / √(depth p n) := by
  filter_upwards [h.depth_exp, h.grows.eventually_gt_atTop 0,
    logN_top.eventually_gt_atTop 0] with n he hd hl
  rw [grid_size, he, scale, sqrt_div hd.le]
  have hl' := Real.sqrt_pos.mpr hl
  have hd' := Real.sqrt_pos.mpr hd
  field_simp
  ring

theorem Regime.size_cap (h : Regime p) :
    ∀ᶠ n in atTop, (grid n).card * p n ≤ scale p n * exp (depth p n) := by
  filter_upwards [h.mean_size, h.grows.eventually_ge_atTop 1,
    h.scale_top.eventually_gt_atTop 0] with n he hd hm
  rw [he]
  exact div_le_self (by positivity) (Real.one_le_sqrt.mpr hd)

theorem Regime.mean_over_speed (h : Regime p) :
    Tendsto (fun n => (grid n).card * p n / speed p n) atTop atTop := by
  have ht := (tendsto_exp_div_pow_atTop 2).comp h.grows
  refine tendsto_atTop_mono' atTop ?_ ht
  filter_upwards [h.mean_size, h.grows.eventually_ge_atTop 1,
    h.scale_top.eventually_gt_atTop 0] with n he hd hm
  have hd' : 0 < depth p n := by linarith
  have hs := Real.sqrt_pos.mpr hd'
  have hb : √(depth p n) ≤ depth p n := by
    nlinarith [sq_sqrt hd'.le]
  rw [he, speed, Function.comp_apply]
  calc
    _ ≤ exp (depth p n) / (√(depth p n) * depth p n) := by
      apply div_le_div_of_nonneg_left (exp_pos _).le (by positivity)
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right hb hd'.le
    _ = _ := by field_simp; ring

theorem Regime.tilt_depth (h : Regime p) (α : ℝ) :
    ∀ᶠ n in atTop, depth (tilt p α) n = α * depth p n := by
  filter_upwards [h.depth_exp] with n he
  change log (n * √(logN n) * (p n * exp ((α-1)*depth p n))) = _
  rw [← mul_assoc, ← he, ← exp_add, log_exp]
  ring

theorem Regime.tilt_valid (h : Regime p) {α : ℝ} (ha : 0 < α) :
    Regime (tilt p α) := by
  have ht := h.tilt_depth α
  have hh : Tendsto (fun n => depth (tilt p α) n / logN n) atTop (𝓝 0) := by
    have he := h.sparse.const_mul α
    rw [mul_zero] at he
    apply he.congr'
    filter_upwards [ht] with n hn
    rw [hn, mul_div_assoc]
  refine ⟨?_, (h.grows.const_mul_atTop ha).congr' (ht.mono fun _ h' => h'.symm), hh⟩
  filter_upwards [h.valid, logN_top.eventually_ge_atTop 1,
    hh.eventually_lt_const zero_lt_one, eventually_gt_atTop (0:ℕ)] with n hp hl hr hn
  have hp' := hp.1
  have ht' : 0 < tilt p α n := mul_pos hp' (exp_pos _)
  have hl' : 0 < logN n := by linarith
  have hb : depth (tilt p α) n < logN n := (div_lt_one hl').mp hr
  have h₁ := Real.exp_lt_exp.mpr hb
  unfold depth at h₁
  rw [exp_log (by positivity), show exp (logN n) = (n:ℝ) from exp_log (by positivity)] at h₁
  have h₂ : (n:ℝ)*tilt p α n ≤ n*√(logN n)*tilt p α n :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) (one_le_sqrt.mpr hl)) ht'.le
  exact ⟨ht', le_of_mul_le_mul_left (by nlinarith) (show (0:ℝ) < n by positivity)⟩

end
end RandomGrid
