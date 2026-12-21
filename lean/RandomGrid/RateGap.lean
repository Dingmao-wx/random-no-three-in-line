import RandomGrid.MomentRates

/-! Separation of the restricted fractional moments from their endpoint rates. -/
namespace RandomGrid
open Real Finset Filter Topology Coupling
noncomputable section

variable {p : ℕ → ℝ} {k : ℕ → ℕ} {γ x δ : ℝ}

theorem Regime.layer_pos (h : Regime p) (hx : 0 < x)
    (hk : Tendsto (fun n => (k n : ℝ) / scale p n) atTop (𝓝 x)) :
    ∀ᶠ n in atTop, (0:ℝ) < k n := by
  filter_upwards [h.scale_top.eventually_gt_atTop 0, hk.eventually_const_lt hx] with n hm hn
  simpa only [zero_mul] using (lt_div_iff₀ hm).mp hn

theorem CountInputs.left_gap (H : CountInputs γ) (hg : 0 ≤ γ) (h : Regime p)
    (hx : 0 < x) (hsub : γ*x^2 < 1)
    (hk : Tendsto (fun n => (k n : ℝ) / scale p n) atTop (𝓝 x)) (hd : 0 < δ) :
    ∃ q b : ℝ, 1 < q ∧ q ≤ 2 ∧ b < q * rate γ x ∧
      UpperRate (speed p) (restrictedMoment p k (Set.Ici δ) q) b := by
  obtain ⟨q,hq,hu,ha⟩ := below_order hg hx hsub
  let z := min (δ*x) x
  have hz : 0 < z := lt_min (mul_pos hd hx) hx
  have hi : z ∈ Set.Icc 0 x := ⟨hz.le,min_le_right _ _⟩
  refine ⟨q,Phi γ x q z,hq,hu,?_,?_⟩
  · rw [← (endpoints γ x (zero_lt_one.trans hq)).1]
    exact ha ⟨le_rfl,hx.le⟩ hi hz
  · apply H.moment p k x h hx hk q hq hu _ isClosed_Ici
    intro w hw hw'
    exact ha.antitoneOn hi hw ((min_le_left _ _).trans ((le_div_iff₀ hx).mp hw'))

theorem above_order (hg : 0 ≤ γ) (hx : 0 < x) (hs : 1 < γ*x^2) :
    ∃ q : ℝ, 1 < q ∧ q ≤ 2 ∧ StrictMonoOn (Phi γ x q) (Set.Icc 0 x) := by
  have h : ∀ᶠ q in 𝓝[>] (1:ℝ), 1 < q ∧ q ≤ 2 ∧
      StrictMonoOn (Phi γ x q) (Set.Icc 0 x) := by
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (show (1:ℝ)<2 by norm_num)).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi 1)), phase_above hg hx.le hs] with q hq hu ha
    exact ⟨hq,hu.le,ha⟩
  exact h.exists

theorem CountInputs.right_gap (H : CountInputs γ) (hg : 0 ≤ γ) (h : Regime p)
    (hx : 0 < x) (hs : 1 < γ*x^2)
    (hk : Tendsto (fun n => (k n : ℝ) / scale p n) atTop (𝓝 x)) (hd : 0 < δ) :
    ∃ q b : ℝ, 1 < q ∧ b < rate γ x ∧
      UpperRate (speed p) (restrictedMoment p k (Set.Iic (1-δ/2)) q) b := by
  obtain ⟨q,hq,hu,ha⟩ := above_order hg hx hs
  let z := max ((1-δ/2)*x) 0
  have hz : z < x := max_lt (by nlinarith) hx
  have hi : z ∈ Set.Icc 0 x := ⟨le_max_right _ _,hz.le⟩
  refine ⟨q,Phi γ x q z,hq,?_,?_⟩
  · rw [← (endpoints γ x (zero_lt_one.trans hq)).2]
    exact ha hi ⟨hx.le,le_rfl⟩ hz
  · apply H.moment p k x h hx hk q hq hu _ isClosed_Iic
    intro w hw hw'
    exact ha.monotoneOn hw hi (((div_le_iff₀ hx).mp hw').trans (le_max_left _ _))

theorem ratio_gap {v f g : ℕ → ℝ} {a b : ℝ} (hv : Tendsto v atTop atTop)
    (hu : UpperRate v f b) (hl : LowerRate v g a) (hab : b < a) :
    ∀ᶠ n in atTop, 0 < g n ∧ f n / g n ≤ exp (-((a-b)/3 * v n)) := by
  have he : 0 < (a-b)/3 := by linarith
  filter_upwards [hu _ he, hl _ he, hv.eventually_gt_atTop 0] with n hf hg hn
  have hp := (exp_pos _).trans_le hg
  refine ⟨hp, (div_le_iff₀ hp).mpr (hf.trans ?_)⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hg (exp_pos _).le)
  rw [← exp_add]
  exact le_of_eq (congrArg exp (by ring))

end
end RandomGrid
