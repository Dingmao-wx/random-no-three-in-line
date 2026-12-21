import RandomGrid.Typical

/-! Conditional overlap of a pair of independent uniform solutions. -/
namespace RandomGrid
open Filter Finset Topology Real Coupling MeasureTheory
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℕ → ℝ} {R : (n : ℕ) → Ω → Finset (Point n)}
    {k : ℕ → ℕ} {γ x δ : ℝ}

theorem CountInputs.ae_overlap (H : CountInputs γ) (hg : 0 ≤ γ) (h : Regime p)
    (law : BernLaw μ p R) (hx : 0 < x) (hs : γ*x^2 < 1)
    (hk : Tendsto (fun n => (k n : ℝ) / scale p n) atTop (𝓝 x)) (hd : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, 0 < Z (R n ω) (k n) ∧
      pairProb (layer (R n ω) (k n)) (fun r => δ * k n ≤ (r : ℝ)) ≤
        exp (-(c * speed p n)) := by
  obtain ⟨q,b,hq,hu,hb,hm⟩ := H.left_gap hg h hx hs hk hd
  have hqp := zero_lt_one.trans hq
  have hdiv : b / q < rate γ x := (div_lt_iff₀ hqp).mpr (by rwa [mul_comm (rate γ x)])
  obtain ⟨a,ha,ha'⟩ := exists_between hdiv
  have hba := (div_lt_iff₀ hqp).mp ha
  obtain ⟨t,hbt,hta⟩ := exists_between hba
  let F := fun n (W : Finset (Point n)) =>
    U (layer W (k n)) (fun r => (r:ℝ) / k n ∈ Set.Ici δ) (q-1)
  have hu' : UpperRate (speed p) (avg p F) b := hm
  refine ⟨a*q-t,sub_pos.mpr hta,?_⟩
  filter_upwards [H.ae_lower hg h law hx hs hk ha',
    law.markov h F (fun _ _ => U_nonneg _ _ _) hu' hbt] with ω hl hf
  filter_upwards [hl,hf,h.layer_pos hx hk] with n hz hf' hk'
  have hp := (exp_pos _).trans_le hz
  have hz' : 0 < Z (R n ω) (k n) := by exact_mod_cast hp
  have he : (fun r : ℕ => δ * k n ≤ (r : ℝ)) =
      (fun r : ℕ => (r:ℝ) / k n ∈ Set.Ici δ) := by
    funext r
    exact propext (le_div_iff₀ hk').symm
  refine ⟨hz',?_⟩
  rw [he]
  refine le_trans (pairProb_le (card_pos.mp hz') _ (sub_pos.mpr hq) (by linarith)) ?_
  rw [show 1+(q-1)=q by ring]
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hp q)).mpr
  refine hf'.le.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (exp_pos _).le hz hqp.le)
    (exp_pos _).le)
  rw [← exp_mul, ← exp_add]
  exact le_of_eq (congrArg exp (by ring))

end
end RandomGrid
