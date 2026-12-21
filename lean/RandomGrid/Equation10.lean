import RandomGrid.SpatialLimit
import RandomGrid.EnergyScale

/-! Both inequalities in (10). The probability μ is the normalization
of the spatial limit ν. A finite upper bound attained frequently by
the normalized information must dominate the full energy of ν. -/
namespace RandomGrid.Directions
open Filter Topology Real MeasureTheory
open scoped NNReal ENNReal
noncomputable section
variable {p : ℕ → ℝ} {k φ r : ℕ → ℕ} {x q t C : ℝ} {μ : Measure Box}


theorem scale_cost (y x q t : ℝ) :
    cost y x q (t*x) = q*(x*redScale q t)^3*y := by
  unfold cost redScale
  ring

theorem SpatialLimit.energy_bound (h : Regime p) (hx : 0 < x)
    (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 x))
    (hq : 1 < q) (h2 : q ≤ 2) (hφ : StrictMono φ) (hr : ∀ i, r i ≤ k (φ i))
    (ht : t ∈ Set.Icc (0:ℝ) 1) (ht' : Tendsto (fun i => (r i:ℝ)/k (φ i)) atTop (𝓝 t))
    {H : ∀ i, 0 < fibreSum k q (φ i) (r i)} (hw : SpatialLimit k φ r hq t H μ)
    (hc : ∃ᶠ i in atTop, infoAt k φ r hq H i ≤ C*speed p (φ i)) :
    EnergyLE μ (C/(q*(x*redScale q t)^3)) := by
  have hp := zero_lt_one.trans hq
  have hm := red_positive hq ht
  intro T B K hT
  rw [le_div_iff₀ (by positivity),mul_comm,← scale_cost]
  apply le_of_forall_pos_sub_le
  intro ε he
  obtain ⟨i,hi,ha,hv⟩ := (hc.and_eventually
    ((hw.test h hx hk hq h2 hφ hr ht ht' hT he).and
      (hφ.tendsto_atTop.eventually (h.speed_top.eventually_gt_atTop 0)))).exists
  exact le_of_mul_le_mul_right (ha.trans hi) hv

def scaleMass (x q t : ℝ) : NNReal := Real.toNNReal (x*redScale q t)

variable [IsProbabilityMeasure μ]

theorem SpatialLimit.equation10 (h : Regime p) (hx : 0 < x)
    (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 x))
    (hq : 1 < q) (h2 : q ≤ 2) (hφ : StrictMono φ) (hr : ∀ i, r i ≤ k (φ i))
    (ht : t ∈ Set.Icc (0:ℝ) 1) (ht' : Tendsto (fun i => (r i:ℝ)/k (φ i)) atTop (𝓝 t))
    {H : ∀ i, 0 < fibreSum k q (φ i) (r i)} (hw : SpatialLimit k φ r hq t H μ)
    (hc : ∃ᶠ i in atTop, infoAt k φ r hq H i ≤ C*speed p (φ i)) :
    let ν := scaleMass x q t • μ
    J ν ≠ ⊤ ∧ q*constant*(J ν).toReal ≤ C ∧
      cost gamma x q (t*x) ≤ q*constant*(J ν).toReal := by
  have hp := zero_lt_one.trans hq
  have hm := mul_pos hx (red_positive hq ht)
  let a := scaleMass x q t
  have har : (a:ℝ) = x*redScale q t := Real.coe_toNNReal _ hm.le
  have ha : a ≠ 0 := by intro hh; rw [hh,NNReal.coe_zero] at har; exact hm.ne har
  obtain ⟨hf,hb⟩ := energy_iff.mp (hw.energy_bound h hx hk hq h2 hφ hr ht ht' hc)
  have hl := (le_div_iff₀ (mul_pos hp (pow_pos hm 3))).mp hb
  have hu : gamma ≤ constant*(J μ).toReal := gamma_eq.trans_le (energy_floor μ hf)
  dsimp only
  rw [energy_scale μ a ha,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.coe_toReal,har,scale_cost]
  refine ⟨ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) hf,?_,?_⟩
  · change q*constant*((x*redScale q t)^3*(J μ).toReal) ≤ C
    linarith only [hl]
  · change _ ≤ q*constant*((x*redScale q t)^3*(J μ).toReal)
    linarith only [mul_le_mul_of_nonneg_left hu (mul_pos hp (pow_pos hm 3)).le]

end
end RandomGrid.Directions
