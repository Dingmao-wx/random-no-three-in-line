import RandomGrid.Phase
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-! The derivative formulation of Section 5. The monotonicity proof in
Phase uses differences, so this provides an independent calculus check. -/
namespace RandomGrid
open Filter Topology Real Set
noncomputable section

theorem phi_deriv (γ s q z : ℝ) (hq : 1 < q) :
    deriv (Phi γ s q) z / (q-1) =
      -1+3*γ*((q-q^(2/3:ℝ))/(q-1))*(s-(1-q^(-(1/3:ℝ)))*z)^2 := by
  have hp := zero_lt_one.trans hq
  have h₁ := ((hasDerivAt_id' z).const_mul (q-1)).const_sub (q*s)
  have h₂ := ((((hasDerivAt_id' z).const_mul (1-q^(-(1/3:ℝ)))).const_sub s).pow 3).const_mul (q*γ)
  have he : q^(2/3:ℝ) = q * q^(-(1/3:ℝ)) := by
    rw [show (2/3:ℝ) = 1 + -(1/3:ℝ) by norm_num,Real.rpow_add hp,Real.rpow_one]
  unfold Phi
  rw [(h₁.sub h₂).deriv,he]
  push_cast
  have hh := sub_pos.mpr hq
  field_simp
  ring

theorem phi_ratio (γ s q z : ℝ) (hq : 1 < q) :
    let w := q^(1/3:ℝ)
    deriv (Phi γ s q) z / (q-1) = -1+3*γ*slopeArg s w z^2/(1+w+w^2) := by
  let w := q^(1/3:ℝ)
  have hp := zero_lt_one.trans hq
  have hw : 1 < w := Real.one_lt_rpow hq (by norm_num)
  have hw' := zero_lt_one.trans hw
  have he : (fun z => Phi γ s q z) = curve γ s w := funext fun i => Phi_eq_curve γ s i hp
  have h₁ := ((hasDerivAt_id' z).const_mul (w^3-1)).const_sub (w^3*s)
  have h₂ := ((((hasDerivAt_id' z).const_mul (w-1)).const_sub (w*s)).pow 3).const_mul γ
  have hq' : w^3 = q := cube_root_cube hp
  change deriv (Phi γ s q) z / (q-1) = -1+3*γ*slopeArg s w z^2/(1+w+w^2)
  rw [show Phi γ s q = curve γ s w from he]
  unfold curve slopeArg
  rw [(h₁.sub h₂).deriv,← hq']
  have hh : 0 < w^3-1 := by rw [hq']; linarith
  push_cast
  field_simp
  ring

theorem phi_uniform {γ s : ℝ} (hg : 0 ≤ γ) (hs : 0 ≤ s) :
    TendstoUniformlyOn (fun q z => deriv (Phi γ s q) z / (q-1))
      (fun _ => γ*s^2-1) (𝓝[>] 1) (Icc 0 s) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε he
  let a := γ*s^2-1
  let lo := fun w : ℝ => -1+3*γ*s^2/(1+w+w^2)
  let hi := fun w : ℝ => -1+3*γ*(w*s)^2/(1+w+w^2)
  have h₀ : 1+(1:ℝ)+1^2 ≠ 0 := by norm_num
  have hl : ContinuousAt lo 1 := by unfold lo; fun_prop (disch := assumption)
  have hu : ContinuousAt hi 1 := by unfold hi; fun_prop (disch := assumption)
  have ht : Tendsto (fun q : ℝ => q ^ (1/3:ℝ)) (𝓝[>] 1) (𝓝 1) := by
    simpa only [Real.one_rpow] using
      (Real.continuousAt_rpow_const 1 (1/3:ℝ) (Or.inl one_ne_zero)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (1:ℝ)))
  filter_upwards [ht.eventually (hl.tendsto.eventually_const_lt
    (show a-ε < lo 1 by unfold a lo; linarith)),ht.eventually (hu.tendsto.eventually_lt_const
    (show hi 1 < a+ε by unfold a hi; linarith)),self_mem_nhdsWithin] with q h₁ h₂ hq
  intro z hz
  have hq' : 1 < q := hq
  let w := q^(1/3:ℝ)
  have hw : 1 < w := Real.one_lt_rpow hq' (by norm_num)
  obtain ⟨h₃,h₄⟩ := slopeArg_bounds hw hz
  have hn := zero_lt_one.trans hw
  have hd : 0 ≤ 1+w+w^2 := by positivity
  have hh := mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hg
  have h₅ : lo w ≤ -1+3*γ*slopeArg s w z^2/(1+w+w^2) := by
    unfold lo
    gcongr
  have h₆ : -1+3*γ*slopeArg s w z^2/(1+w+w^2) ≤ hi w := by
    unfold hi
    have := hs.trans h₃
    gcongr
  rw [Real.dist_eq,phi_ratio γ s q z hq',abs_lt]
  change -ε < a - (-1+3*γ*slopeArg s w z^2/(1+w+w^2)) ∧ _ < ε
  constructor <;> linarith only [lt_of_lt_of_le h₁ h₅,lt_of_le_of_lt h₆ h₂]

end
end RandomGrid
