import RandomGrid.CompactActions

/-! Extract a weakly convergent subsequence of the actual tagged
one-site marginals in Section 4. -/
namespace RandomGrid.Directions
open Finset Real Filter Topology Tagged Coupling MeasureTheory
noncomputable section
variable {p : ℕ → ℝ} {k φ r : ℕ → ℕ} {x q t : ℝ}

def gridAction (p : ℕ → ℝ) (k φ r : ℕ → ℕ) {q : ℝ} (hq : 1 < q)
    (H : ∀ i, 0 < fibreSum k q (φ i) (r i)) (i : ℕ) : C(Box,ℝ) →ₗ[ℝ] ℝ where
  toFun f := ((k (φ i):ℝ)/scale p (φ i)) * tally (initial (gridLaw hq (H i)) q) f
  map_add' f g := by simp [tally,mul_add,sum_add_distrib]
  map_smul' a f := by
    simp only [tally,ContinuousMap.smul_apply,smul_eq_mul,RingHom.id_apply]
    simp_rw [mul_left_comm _ a,← mul_sum]
    exact mul_left_comm _ _ _

theorem extract_grid (h : Regime p) (hx : 0 < x)
    (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 x))
    (hφ : StrictMono φ) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (ht' : Tendsto (fun i => (r i:ℝ)/k (φ i)) atTop (𝓝 t)) (hq : 1 < q)
    (H : ∀ i, 0 < fibreSum k q (φ i) (r i)) :
    ∃ (ψ : ℕ → ℕ) (ν : Measure Box), StrictMono ψ ∧ IsFiniteMeasure ν ∧
      GridLimit p k (φ ∘ ψ) (r ∘ ψ) hq (fun i => H (ψ i)) ν := by
  let L := gridAction p k φ r hq H
  have hp (i : ℕ) (f : C(Box,ℝ)) (hf : 0 ≤ f) : 0 ≤ L i f := by
    have hn : 0 ≤ scale p (φ i) := by unfold scale; positivity
    change 0 ≤ (k (φ i):ℝ)/scale p (φ i)*tally (initial (gridLaw hq (H i)) q) f
    refine mul_nonneg (by positivity) (sum_nonneg ?_)
    intro y _
    exact mul_nonneg (mul_nonneg ((gridLaw hq (H i)).nn _) (factor_range hq y).1)
      (hf (siteBox y))
  have he : Tendsto (fun i => L i 1) atTop (𝓝 (x*redScale q t)) := by
    have hf : Continuous (redScale q) := by unfold redScale; fun_prop
    refine ((hk.comp hφ.tendsto_atTop).mul (hf.continuousAt.tendsto.comp ht')).congr' ?_
    filter_upwards [hφ.tendsto_atTop.eventually (h.layer_pos hx hk)] with i hi
    simp only [L,gridAction,LinearMap.coe_mk,AddHom.coe_mk,tally,ContinuousMap.one_apply,
      Function.comp_apply,redScale,mul_one,initial_mass hq (H i) (by exact_mod_cast hi)]
  obtain ⟨ψ,ν,hψ,hν,hw⟩ := compact_actions L hp (mul_pos hx (red_positive hq ht)) he
  exact ⟨ψ,ν,hψ,hν,fun f hf => hw ⟨f,hf⟩⟩

end
end RandomGrid.Directions
