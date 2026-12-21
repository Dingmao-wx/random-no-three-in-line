import RandomGrid.Singular

/-! Monotone truncation of the density controls its full cubic integral. -/
namespace RandomGrid.Directions
open Real MeasureTheory Filter Set
noncomputable section

variable {μ : Measure Box} [IsProbabilityMeasure μ] {c : ℝ}

theorem density_mul (ha : rho μ ≪ xi) {g : Screen → ℝ} (hg : Integrable g (rho μ)) :
    Integrable (fun s => density μ s * g s) xi := by
  apply (integrable_withDensity_iff_integrable_smul' ((rho μ).measurable_rnDeriv xi)
    ((rho μ).rnDeriv_lt_top xi) (g := g)).mp
  rwa [Measure.withDensity_rnDeriv_eq _ _ ha]

def clip (μ : Measure Box) (k : ℕ) (s : Screen) := min (density μ s) (k:ℝ)

theorem clip_measurable (μ : Measure Box) (k : ℕ) : Measurable (clip μ k) :=
  (density_measurable μ).min measurable_const

theorem clip_range (μ : Measure Box) (k : ℕ) (s : Screen) : clip μ k s ∈ Icc (0:ℝ) k :=
  ⟨le_min (density_nn _ _) (Nat.cast_nonneg _),min_le_right _ _⟩

theorem EnergyLE.truncated (h : EnergyLE μ c) (k : ℕ) :
    constant * (∫ s, (clip μ k s)^3 ∂xi) ≤ c := by
  have ht := h.measurable (Nat.cast_nonneg k) (clip_measurable μ k) (clip_range μ k)
  have hh : (∫ s, clip μ k s ^ 3 ∂xi) ≤ ∫ s, clip μ k s ^ 2 ∂rho μ := by
    rw [density_integral h.ac]
    apply integral_mono (bounded_power (clip_measurable μ k) (clip_range μ k) 3)
      (density_mul h.ac (bounded_power (clip_measurable μ k) (clip_range μ k) 2))
    intro s
    change (clip μ k s)^3 ≤ density μ s * (clip μ k s)^2
    rw [pow_succ',pow_two]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (mul_self_nonneg _)
  unfold dualValue at ht
  linarith only [ht,mul_le_mul_of_nonneg_left hh constant_pos.le]

def cubeIntegral (μ : Measure Box) := ∫ s, density μ s ^ 3 ∂xi

theorem EnergyLE.integrable (h : EnergyLE μ c) :
    Integrable (fun s => density μ s ^ 3) xi := by
  let f := fun k s => ENNReal.ofReal (clip μ k s ^ 3)
  have hm : Monotone f := by
    intro i j hij s
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (clip_range μ i s).1
      (min_le_min le_rfl (by exact_mod_cast hij : (i:ℝ) ≤ j)) _)
  have he (s : Screen) : ENNReal.ofReal (density μ s ^ 3) = ⨆ k, f k s := by
    apply le_antisymm
    · obtain ⟨k,hk⟩ := exists_nat_gt (density μ s)
      exact le_iSup_of_le k (by simp only [f,clip,min_eq_left hk.le]; exact le_rfl)
    · exact iSup_le (fun k => ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (clip_range μ k s).1 (min_le_left _ _) 3))
  refine ⟨((density_measurable μ).pow_const 3).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun s => pow_nonneg (density_nn μ s) 3))]
  simp_rw [he]
  rw [lintegral_iSup (f := f) (fun k => ((clip_measurable μ k).pow_const 3).ennreal_ofReal) hm]
  refine lt_of_le_of_lt (iSup_le (fun k => ?_)) (ENNReal.ofReal_lt_top (r := c/constant))
  unfold f
  rw [← ofReal_integral_eq_lintegral_ofReal
    (bounded_power (clip_measurable μ k) (clip_range μ k) 3)
    (Eventually.of_forall (fun s => pow_nonneg (clip_range μ k s).1 3))]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ constant_pos).mpr
    (by rw [mul_comm]; exact h.truncated k))

theorem EnergyLE.cube_bound (h : EnergyLE μ c) : constant * cubeIntegral μ ≤ c := by
  have ht := integral_tendsto_of_tendsto_of_monotone
    (f := fun k s => clip μ k s ^ 3)
    (fun k => bounded_power (clip_measurable μ k) (clip_range μ k) 3) h.integrable
    (Eventually.of_forall (fun s i j hij => pow_le_pow_left₀ (clip_range μ i s).1
      (min_le_min le_rfl (by exact_mod_cast hij : (i:ℝ) ≤ j)) 3))
    (Eventually.of_forall (fun s => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (density μ s)] with k hk
      simp [clip,min_eq_left hk]))
  exact le_of_tendsto (ht.const_mul constant) (Eventually.of_forall h.truncated)

end
end RandomGrid.Directions
