import RandomGrid.TestBound

/-! Limits of truncated deterministic tests and the information bound (10). -/
namespace RandomGrid
open Finset Real Filter Topology Tagged Coupling
noncomputable section

def testRate (γ q x t δ : ℝ) :=
  q*(1-δ)^2 * (((1-δ)*x)^3 * ((1-3*δ)*γ*(redScale q t)^3 - 2*δ))

variable {p : ℕ → ℝ} {k φ r : ℕ → ℕ} {x γ q t δ : ℝ}

theorem testCost_limit (h : Regime p)
    (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 x))
    (hφ : StrictMono φ) (ht : Tendsto (fun i => (r i:ℝ)/k (φ i)) atTop (𝓝 t))
    (hd : 0 < δ) (hu : δ < 1) (γ q U : ℝ) :
    Tendsto (fun i => testCost γ q δ U (φ i) (k (φ i)) ((r i:ℝ)/k (φ i)) / speed p (φ i))
      atTop (𝓝 (testRate γ q x t δ)) := by
  have hm := (h.choose_limit (h.cut_limit hk hu)).comp hφ.tendsto_atTop
  have hp := (pair_error_limit h hk hd).comp hφ.tendsto_atTop
  have hs := (layer_over_speed h hk).comp hφ.tendsto_atTop
  have hc : Continuous (fun y => (1-3*δ)*γ*(redScale q y)^3 - 2*δ) := by
    unfold redScale
    fun_prop
  have hv := hc.continuousAt.tendsto.comp ht
  have he := (((hm.mul hv).sub (hp.const_mul (288*U/offCost δ))).const_mul
    (q*(1-δ)^2)).sub (hs.const_mul 2)
  simp only [mul_zero, sub_zero] at he
  refine he.congr ?_
  intro i
  simp only [Function.comp_apply,testCost,unitCost,div_eq_mul_inv,mul_inv_rev]
  ring

theorem near_test (γ q x t : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/4 ∧ cost γ x q (t*x) - ε < testRate γ q x t δ := by
  have hc : Continuous (testRate γ q x t) := by unfold testRate; fun_prop
  have heq : testRate γ q x t 0 = cost γ x q (t*x) := by unfold testRate redScale cost; ring
  have hh := hc.continuousAt.tendsto.eventually_const_lt
    (by rw [heq]; exact sub_lt_self _ he : cost γ x q (t*x) - ε < testRate γ q x t 0)
  have ht : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ < 1/4 ∧
      cost γ x q (t*x) - ε < testRate γ q x t δ := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/4)).filter_mono
        (nhdsWithin_le_nhds (s := Set.Ioi 0)), hh.filter_mono nhdsWithin_le_nhds] with d hd hu ha
    exact ⟨hd,hu,ha⟩
  exact ht.exists

theorem TestBound.projection (H : TestBound γ) (h : Regime p) (hx : 0 < x)
    (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 x)) (hq : 1 < q) (h2 : q ≤ 2) :
    ProjectionLower γ p k x q hq := by
  intro φ r hφ hr t _ ht ε he
  obtain ⟨δ,hd,hu,hδ⟩ := near_test γ q x t he
  let C := max 0 (cost γ x q (t*x))
  obtain ⟨U,hU⟩ := H.finite h hx hk hq h2 (show 0 ≤ C from le_max_left _ _) hd hu
  have hlim := testCost_limit h hk hφ ht hd (by linarith) γ q U
  filter_upwards [hφ.tendsto_atTop.eventually hU, hlim.eventually_const_lt hδ,
    hφ.tendsto_atTop.eventually (h.speed_top.eventually_gt_atTop 0)] with i hi ha hv
  intro hs
  rcases le_total (totalInfo (grid_sub (n := φ i) (k := k (φ i))) grid_card hq hs)
    (C * speed p (φ i)) with hb|hb
  · exact ((lt_div_iff₀ hv).mp ha).le.trans (hi _ (hr i) hs hb)
  · exact (mul_le_mul_of_nonneg_right ((sub_le_self _ he.le).trans (le_max_right _ _)) hv.le).trans hb

theorem TestBound.count (H : TestBound γ)
    (scan : ∀ (p : ℕ → ℝ) (k : ℕ → ℕ) (x : ℝ), Regime p → 0 < x →
      Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 x) → ScanLower γ p k x) :
    CountInputs γ :=
  EnergyInputs.count ⟨scan, fun _ _ _ h hx hk _ hq h2 => H.projection h hx hk hq h2⟩

end
end RandomGrid
