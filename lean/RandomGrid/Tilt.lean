import RandomGrid.Scales
import RandomGrid.Phase

/-! Changes of environment, speed and layer size in §5. -/
namespace RandomGrid
open Real Filter Topology
noncomputable section

variable {p : ℕ → ℝ} {α γ x : ℝ}

theorem Regime.tilt_scale (h : Regime p) (ha : 0 < α) :
    ∀ᶠ n in atTop, scale (tilt p α) n = √α * scale p n := by
  filter_upwards [h.tilt_depth α] with n he
  unfold scale
  rw [he, mul_div_assoc, sqrt_mul ha.le]
  ring

theorem Regime.tilt_speed (h : Regime p) (ha : 0 < α) :
    ∀ᶠ n in atTop, speed (tilt p α) n = (α * √α) * speed p n := by
  filter_upwards [h.tilt_depth α, h.tilt_scale ha] with n hd hm
  unfold speed
  rw [hd, hm]
  ring

theorem Regime.tilt_layer (h : Regime p) (ha : 0 < α) {k : ℕ → ℕ}
    (hk : Tendsto (fun n => (k n : ℝ) / scale p n) atTop (𝓝 x)) :
    Tendsto (fun n => (k n : ℝ) / scale (tilt p α) n) atTop (𝓝 (x / √α)) := by
  refine (hk.div_const (√α)).congr' ?_
  filter_upwards [h.tilt_scale ha] with n hm
  rw [hm, div_mul_eq_div_div_swap]

theorem Regime.round_layer (h : Regime p) (hx : 0 < x) :
    Tendsto (fun n => (⌈x * scale p n⌉₊ : ℝ) / scale p n) atTop (𝓝 x) := by
  have hl : Tendsto (fun _ : ℕ => x) atTop (𝓝 x) := tendsto_const_nhds
  have hu : Tendsto (fun n => x + 1 / scale p n) atTop (𝓝 x) := by
    simpa using hl.add (tendsto_const_nhds.div_atTop h.scale_top (a := (1:ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [h.scale_top.eventually_gt_atTop 0] with n hn
    exact (le_div_iff₀ hn).mpr (Nat.le_ceil _)
  · filter_upwards [h.scale_top.eventually_gt_atTop 0] with n hn
    rw [div_le_iff₀ hn, add_mul, div_mul_cancel₀ _ hn.ne']
    exact (Nat.ceil_lt_add_one (mul_nonneg hx.le hn.le)).le

theorem rescale_rate (γ x : ℝ) (ha : 0 < α) :
    rate γ (x / √α) * (α * √α) = α*x - γ*x^3 := by
  have hs := sqrt_pos.mpr ha
  unfold rate
  rw [div_pow, pow_succ (√α) 2, sq_sqrt ha.le]
  field_simp
  ring

theorem threshold_change (ha : 0 < α) (he : γ*x^2 < α) :
    γ*(x / √α)^2 < 1 := by
  rw [div_pow, sq_sqrt ha.le, ← mul_div_assoc, div_lt_one ha]
  exact he

theorem LowerRate.change_speed {v v' F : ℕ → ℝ} {c b : ℝ}
    (h : LowerRate v' F b) (hc : 0 < c)
    (he : ∀ᶠ n in atTop, v' n = c*v n) : LowerRate v F (b*c) := by
  intro ε hε
  filter_upwards [h (ε/c) (div_pos hε hc), he] with n hn hv
  rw [hv, ← mul_assoc, sub_mul, div_mul_cancel₀ _ hc.ne'] at hn
  exact hn

theorem UpperRate.change_speed {v v' F : ℕ → ℝ} {c b : ℝ}
    (h : UpperRate v' F b) (hc : 0 < c)
    (he : ∀ᶠ n in atTop, v' n = c*v n) : UpperRate v F (b*c) := by
  intro ε hε
  filter_upwards [h (ε/c) (div_pos hε hc), he] with n hn hv
  rw [hv, ← mul_assoc, add_mul, div_mul_cancel₀ _ hc.ne'] at hn
  exact hn

theorem nearby_parameters {b : ℝ} (hsub : γ*x^2 < 1) (hb : b < rate γ x) :
    ∃ y α : ℝ, x < y ∧ 0 < α ∧ α < 1 ∧ γ*y^2 < α ∧
      b+(y-x) < α*y - γ*y^3 := by
  have h₁ : ∀ᶠ t in 𝓝 (0:ℝ), γ*(x+t)^2 < 1-t :=
    (show Continuous (fun t : ℝ => γ*(x+t)^2) by fun_prop).continuousAt.eventually_lt
      (show Continuous (fun t : ℝ => 1-t) by fun_prop).continuousAt
      (by simpa using hsub)
  have h₂ : ∀ᶠ t in 𝓝 (0:ℝ), b+((x+t)-x) < (1-t)*(x+t)-γ*(x+t)^3 :=
    (show Continuous (fun t : ℝ => b+((x+t)-x)) by fun_prop).continuousAt.eventually_lt
      (show Continuous (fun t : ℝ => (1-t)*(x+t)-γ*(x+t)^3) by fun_prop).continuousAt
      (by simpa [rate] using hb)
  have h₃ : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t < 1 ∧ γ*(x+t)^2 < 1-t ∧
      b+((x+t)-x) < (1-t)*(x+t)-γ*(x+t)^3 := by
    filter_upwards [self_mem_nhdsWithin, eventually_lt_nhds (show (0:ℝ)<1 by norm_num)
      |>.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0)),
      h₁.filter_mono nhdsWithin_le_nhds, h₂.filter_mono nhdsWithin_le_nhds]
      with t ht hlt ha hd
    exact ⟨ht, hlt, ha, hd⟩
  obtain ⟨t, ht, hlt, ha, hd⟩ := h₃.exists
  exact ⟨x+t, 1-t, by linarith, by linarith, by linarith, ha, hd⟩

end
end RandomGrid
