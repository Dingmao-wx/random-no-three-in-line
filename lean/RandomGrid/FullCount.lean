import RandomGrid.EntropyReduction

/-! Both equalities in (12) with the deterministic count written as a
logarithmic deficit against k log N - log k!. -/
namespace RandomGrid
open Filter Real Topology Finset Coupling
noncomputable section

variable {p : ℕ → ℝ} {k : ℕ → ℕ} {γ x : ℝ}

theorem CountInputs.full_grid_limit (H : CountInputs γ) (h : Regime p) (hx : 0 < x)
    (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 x)) :
    (∀ᶠ n in atTop, 0 < fullCount k n) ∧
    Tendsto (fun n => (freeLog n (k n) - log (fullCount k n)) / speed p n)
      atTop (𝓝 (γ*x^3)) := by
  have hm := H.mean p k x h hx hk
  rw [mean_eq_weighted] at hm
  obtain ⟨hw,hl⟩ := hm.log_limit h.speed_top
  have hp : ∀ᶠ n in atTop, 0 < fullCount k n := by
    filter_upwards [hw] with n hn
    have hz : (0:ℝ) ≤ fullCount k n := Nat.cast_nonneg _
    exact hz.lt_of_ne fun he => by
      change 0 < fullCount k n * (p n)^(k n) at hn
      rw [← he,zero_mul] at hn
      exact lt_irrefl _ hn
  have ht := (h.free_log hx hk).sub hl
  rw [rate, sub_sub_cancel] at ht
  refine ⟨hp,ht.congr' ?_⟩
  filter_upwards [hp,h.valid] with n hn hv
  change _ - log (fullCount k n * (p n)^(k n)) / speed p n = _
  rw [log_mul hn.ne' (pow_pos hv.1 _).ne',log_pow,← sub_div]
  ring

theorem CountInputs.scan_lower (H : CountInputs γ) (h : Regime p) (hx : 0 < x)
    (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 x)) :
    ScanLower γ p k x := by
  intro ε he
  obtain ⟨hp,hl⟩ := H.full_grid_limit h hx hk
  filter_upwards [hp,hl.eventually_lt_const (lt_add_of_pos_right _ he),
    h.speed_top.eventually_gt_atTop 0] with n hn hv hs
  exact ⟨hn,by linarith [(div_lt_iff₀ hs).mp hv]⟩

end
end RandomGrid
