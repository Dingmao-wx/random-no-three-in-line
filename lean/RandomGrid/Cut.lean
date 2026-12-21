import RandomGrid.CubicScale

/-! Endpoint effects for truncating the information sum. -/
namespace RandomGrid
open Real Filter Topology
noncomputable section

def cut (δ : ℝ) (k : ℕ) := ⌊(1-δ)*k⌋₊

variable {p : ℕ → ℝ} {k : ℕ → ℕ} {x δ : ℝ}

theorem cut_le (hu : δ < 1) (j : ℕ) : (cut δ j : ℝ) ≤ (1-δ)*j :=
  Nat.floor_le (mul_nonneg (sub_nonneg.mpr hu.le) (Nat.cast_nonneg _))

theorem Regime.cut_limit (h : Regime p)
    (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 x)) (hu : δ < 1) :
    Tendsto (fun n => ((cut δ (k n)+2:ℕ):ℝ)/scale p n) atTop (𝓝 ((1-δ)*x)) := by
  have ht := hk.const_mul (1-δ)
  have ht' := ht.add ((tendsto_const_nhds (x := (2:ℝ))).div_atTop h.scale_top)
  rw [add_zero] at ht'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht ht' ?_ ?_
  · filter_upwards [h.scale_top.eventually_gt_atTop 0] with n hn
    rw [← mul_div_assoc,div_le_div_iff_of_pos_right hn]
    push_cast
    have hh : (1-δ)*k n < (cut δ (k n):ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  · filter_upwards [h.scale_top.eventually_gt_atTop 0] with n hn
    rw [← mul_div_assoc,← add_div,div_le_div_iff_of_pos_right hn]
    push_cast
    exact add_le_add_right (cut_le hu _) _

theorem Regime.cut_fit (h : Regime p) (hx : 0 < x)
    (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 x)) (hd : 0 < δ) (hu : δ < 1) :
    ∀ᶠ n in atTop, cut δ (k n)+2 ≤ k n := by
  have ht := (h.cut_limit hk hu).eventually_lt hk (by nlinarith)
  filter_upwards [ht,h.scale_top.eventually_gt_atTop 0] with n hlt hn
  exact_mod_cast ((div_lt_div_iff_of_pos_right hn).mp hlt).le

end
end RandomGrid
