import RandomGrid.SpatialFinite

/-! Weak convergence is expressed by integration against every
continuous function on the compact square. The two tags have the
same spatial embedding. -/
namespace RandomGrid.Directions
open Real Filter Topology Finset Tagged Coupling MeasureTheory
noncomputable section
variable {p : ℕ → ℝ} {k φ r : ℕ → ℕ} {x q t : ℝ} {μ : Measure Box}

def SpatialLimit (k φ r : ℕ → ℕ) {q : ℝ} (hq : 1 < q) (t : ℝ)
    (H : ∀ i, 0 < fibreSum k q (φ i) (r i)) (μ : Measure Box) :=
  ∀ f : Box → ℝ, Continuous f →
    Tendsto (fun i => tally (initial (gridLaw hq (H i)) q) f) atTop
      (𝓝 (redScale q t * ∫ z, f z ∂μ))

def infoAt (k φ r : ℕ → ℕ) {q : ℝ} (hq : 1 < q)
    (H : ∀ i, 0 < fibreSum k q (φ i) (r i)) (i : ℕ) :=
  totalInfo (grid_sub (n := φ i) (k := k (φ i))) grid_card hq (H i)

theorem red_positive (hq : 1 < q) (ht : t ∈ Set.Icc (0:ℝ) 1) : 0 < redScale q t := by
  have hp := zero_lt_one.trans hq
  have hu := Real.rpow_le_one_of_one_le_of_nonpos hq.le (by norm_num : -(1/3:ℝ) ≤ 0)
  unfold redScale
  linarith [Real.rpow_pos_of_pos hp (-(1/3:ℝ)),
    mul_le_of_le_one_right (sub_nonneg.mpr hu) ht.2]

theorem SpatialLimit.test (h : Regime p) (hx : 0 < x)
    (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 x))
    (hq : 1 < q) (h2 : q ≤ 2) (hφ : StrictMono φ) (hr : ∀ i, r i ≤ k (φ i))
    (ht : t ∈ Set.Icc (0:ℝ) 1) (ht' : Tendsto (fun i => (r i:ℝ)/k (φ i)) atTop (𝓝 t))
    {H : ∀ i, 0 < fibreSum k q (φ i) (r i)} (hw : SpatialLimit k φ r hq t H μ)
    {T : Test} {B K : ℝ} (hT : Admissible T B K)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop,
      (cost (∫ z, payoff T z ∂μ) x q (t*x) - ε)*speed p (φ i) ≤ infoAt k φ r hq H i := by
  let y := ∫ z, payoff T z ∂μ
  obtain ⟨δ,hd,hu,hδ⟩ := near_test y q x t he
  let C := max 0 (cost y x q (t*x))
  obtain ⟨U,hU⟩ := hT.finite_test h hx hk hq h2 (show 0 ≤ C from le_max_left _ _) hd hu y
  have hlim := testCost_limit h hk hφ ht' hd (by linarith) y q U
  have hf : Continuous (redScale q) := by unfold redScale; fun_prop
  have hs := (hf.continuousAt.tendsto.comp ht').mul_const (y-δ/4)
  have hp := hs.eventually_lt (hw _ hT.continuous_payoff)
    (mul_lt_mul_of_pos_left (sub_lt_self y (by positivity : 0 < δ/4)) (red_positive hq ht))
  filter_upwards [hφ.tendsto_atTop.eventually hU,hlim.eventually_const_lt hδ,hp,
    hφ.tendsto_atTop.eventually (h.speed_top.eventually_gt_atTop 0)] with i hi ha hb hv
  rcases le_total (infoAt k φ r hq H i) (C * speed p (φ i)) with h₁|h₁
  · exact ((lt_div_iff₀ hv).mp ha).le.trans (hi _ (hr i) (H i) hb.le h₁)
  · exact (mul_le_mul_of_nonneg_right ((sub_le_self _ he.le).trans (le_max_right _ _)) hv.le).trans h₁

end
end RandomGrid.Directions
