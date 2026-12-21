import RandomGrid.EarlyMass

/-! Uniform o(1) loss on 0 ≤ i ≤ (1-δ)k. Here exp(δ log n)/N is
exactly n^(-2+δ), and d=o(log n) is essential for the convergence. -/
namespace RandomGrid.Tagged
open Filter Finset Real Topology Coupling
noncomputable section

theorem threshold_eq {n : ℕ} (hn : 0 < n) (δ : ℝ) :
    exp (δ*logN n) / (grid n).card = (n:ℝ)^((-2:ℝ)+δ) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  rw [grid_size,logN,mul_comm δ,← rpow_def_of_pos hp δ,rpow_add hp,rpow_neg hp.le,
    rpow_two,div_eq_mul_inv,mul_comm]

theorem heavy_vanish {p : ℕ → ℝ} {k : ℕ → ℕ} {x δ C ε : ℝ}
    (h : Regime p) (hx : 0 < x)
    (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 x))
    (hd : 0 < δ) (hC : 0 ≤ C) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (r i : ℕ) (q : ℝ) (hq : 1 < q)
      (hs : 0 < overlapSum (grid n) (layer (grid n) (k n)) r q),
      q ≤ 2 → r ≤ k n → (i:ℝ) ≤ (1-δ)*k n →
      totalInfo grid_sub grid_card hq hs ≤ C * speed p n →
      removed hq hs (δ * logN n) i < ε := by
  let A := 2*C/x
  have ha : 0 ≤ A := by unfold A; positivity
  have ht := (h.sparse.const_mul A).add
    ((tendsto_const_nhds (x := (2:ℝ))).div_atTop logN_top)
  rw [mul_zero,add_zero] at ht
  have hd' : 0 < δ*δ*ε := by positivity
  filter_upwards [ht.eventually_lt_const hd',logN_top.eventually_gt_atTop 0,
    h.grows.eventually_gt_atTop 0,h.scale_top.eventually_gt_atTop 0,h.layer_pos hx hk,
    hk.eventually_const_lt (by linarith : x/2 < x), eventually_gt_atTop (0:ℕ)]
    with n ht' hn hd₀ hm hk' hx' hn'
  intro r i q hq hs h2 hr hi hu
  have hi' : i < k n := by
    have : (i:ℝ) < k n := by nlinarith [mul_pos hd hk']
    exact_mod_cast this
  have hl := early_mass hq h2 hs hn' hi' hr (mul_pos hd hn).le
  have hx'' : C * scale p n ≤ A * k n := by
    have hh := mul_le_mul_of_nonneg_left ((lt_div_iff₀ hm).mp hx').le ha
    have hax : A * (x/2) = C := by unfold A; field_simp
    rwa [← mul_assoc,hax] at hh
  have hb : C * speed p n ≤ A * depth p n * k n := by
    unfold speed
    linarith [mul_le_mul_of_nonneg_right hx'' hd₀.le]
  rw [← mul_div_assoc,← add_div,div_lt_iff₀ hn] at ht'
  have hv := mul_lt_mul_of_pos_right ht' hk'
  have hi'' : δ*k n ≤ (k n:ℝ)-i := by linarith
  have hz := mul_le_mul_of_nonneg_right hi'' (show 0 ≤ δ*logN n*ε by positivity)
  have hkn : 0 < (k n:ℝ)-i := (mul_pos hd hk').trans_le hi''
  apply lt_of_mul_lt_mul_left _ (mul_pos hkn (mul_pos hd hn)).le
  linarith only [hl,hu,hb,hv,hz]

end
end RandomGrid.Tagged
