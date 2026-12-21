import RandomGrid.Equation10
import RandomGrid.FiniteEnergy

/-! The unnormalized measure used in the paper. Test functions are
continuous on the compact square. Thus no boundedness condition is lost. -/
namespace RandomGrid.Directions
open Filter Topology Real MeasureTheory Tagged Coupling Finset
open scoped NNReal ENNReal
noncomputable section
variable {p : ℕ → ℝ} {k φ r : ℕ → ℕ} {x q t C : ℝ} {ν : Measure Box}
    {hq : 1 < q} {H : ∀ i, 0 < fibreSum k q (φ i) (r i)}

def GridLimit (p : ℕ → ℝ) (k φ r : ℕ → ℕ) {q : ℝ} (hq : 1 < q)
    (H : ∀ i, 0 < fibreSum k q (φ i) (r i)) (ν : Measure Box) :=
  ∀ f : Box → ℝ, Continuous f → Tendsto (fun i =>
    ((k (φ i):ℝ)/scale p (φ i))*tally (initial (gridLaw hq (H i)) q) f) atTop (𝓝 (∫ z, f z ∂ν))

theorem GridLimit.mass (hw : GridLimit p k φ r hq H ν)
    (h : Regime p) (hx : 0 < x)
    (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 x))
    (hφ : StrictMono φ) (ht' : Tendsto (fun i => (r i:ℝ)/k (φ i)) atTop (𝓝 t)) :
    ν.real Set.univ = x*redScale q t := by
  have hh := hw (fun _ => 1) continuous_const
  simp only [tally,mul_one,integral_const,smul_eq_mul] at hh
  have hf : Continuous (redScale q) := by unfold redScale; fun_prop
  refine tendsto_nhds_unique hh (((hk.comp hφ.tendsto_atTop).mul
    (hf.continuousAt.tendsto.comp ht')).congr' ?_)
  filter_upwards [hφ.tendsto_atTop.eventually (h.layer_pos hx hk)] with i hi
  simp only [Function.comp_apply,redScale,initial_mass hq (H i) (by exact_mod_cast hi)]

theorem GridLimit.equation10 [IsFiniteMeasure ν] (hw : GridLimit p k φ r hq H ν)
    (h : Regime p) (hx : 0 < x)
    (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 x))
    (h2 : q ≤ 2) (hφ : StrictMono φ) (hr : ∀ i, r i ≤ k (φ i))
    (ht : t ∈ Set.Icc (0:ℝ) 1) (ht' : Tendsto (fun i => (r i:ℝ)/k (φ i)) atTop (𝓝 t))
    (hc : ∃ᶠ i in atTop, infoAt k φ r hq H i ≤ C*speed p (φ i)) :
    J ν ≠ ⊤ ∧ q*constant*(J ν).toReal ≤ C ∧ cost gamma x q (t*x) ≤ q*constant*(J ν).toReal := by
  have hm := hw.mass h hx hk hφ ht'
  have hp := mul_pos hx (red_positive hq ht)
  have hn : ν ≠ 0 := by
    intro hz
    rw [hz] at hm
    exact hp.ne ((show (0:ℝ) = (0 : Measure Box).real Set.univ by simp [Measure.real]).trans hm)
  obtain ⟨μ,a,hμ,ha,rfl⟩ := normalize_positive ν hn
  have he : (a:ℝ) = x*redScale q t := by
    simpa [Measure.real,Measure.smul_apply,ENNReal.smul_def] using hm
  have hw' : SpatialLimit k φ r hq t H μ := by
    intro f hf
    have hl := hw f hf
    rw [integral_smul_nnreal_measure,NNReal.smul_def,smul_eq_mul,he,mul_assoc] at hl
    have hu := hl.div (hk.comp hφ.tendsto_atTop) hx.ne'
    rw [mul_div_cancel_left₀ _ hx.ne'] at hu
    refine hu.congr' ?_
    filter_upwards [(hk.comp hφ.tendsto_atTop).eventually_const_lt hx] with i hi
    exact mul_div_cancel_left₀ _ hi.ne'
  have he' : scaleMass x q t = a := NNReal.eq ((Real.coe_toNNReal _ hp.le).trans he.symm)
  simpa only [he'] using hw'.equation10 h hx hk hq h2 hφ hr ht ht' hc

end
end RandomGrid.Directions
