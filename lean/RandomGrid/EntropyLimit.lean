import RandomGrid.Bias
import RandomGrid.Critical
import RandomGrid.Diameter

/-! Vanishing symmetric relative entropy per unit speed, including the threshold. -/
namespace RandomGrid
open Finset Filter Real Topology Coupling
noncomputable section

variable {p : ℕ → ℝ} {k : ℕ → ℕ} {γ x ε : ℝ}

theorem CountInputs.small_excess (H : CountInputs γ) (hg : 0 ≤ γ) (h : Regime p)
    (hx : 0 < x) (hs : 1 ≤ γ*x^2)
    (hk : Tendsto (fun n => (k n : ℝ) / scale p n) atTop (𝓝 x)) (he : 0 < ε) :
    ∃ θ b : ℝ, 0 < θ ∧ b < rate γ x + θ*ε ∧
      UpperRate (speed p) (layerMoment p k (1+θ)) b := by
  rcases hs.eq_or_lt with hc|hc
  · let θ := min 1 (ε/(2*x))
    have ht : 0 < θ := lt_min zero_lt_one (by positivity)
    have h1 : 1 < 1+θ := by linarith
    have h2 : 1+θ ≤ 2 := by linarith [show θ ≤ 1 from min_le_left _ _]
    have hm : θ*(2*x) ≤ ε := (le_div_iff₀ (by positivity : 0 < 2*x)).mp (min_le_right _ _)
    have hr : rate γ x = 0 := by unfold rate; nlinarith [congrArg (fun z : ℝ => z*x) hc]
    refine ⟨θ,x*θ^2,ht,?_,?_⟩
    · rw [hr]
      nlinarith [mul_le_mul_of_nonneg_right hm ht.le, mul_pos ht he]
    · rw [← restricted_univ p k h1]
      apply H.moment p k x h hx hk _ h1 h2 _ isClosed_univ
      intro z hz _
      simpa only [add_sub_cancel_left] using critical_bound hg hx.le hc.symm h1 hz
  · obtain ⟨q,hq,hu,ha⟩ := above_order hg hx hc
    refine ⟨q-1, rate γ x, sub_pos.mpr hq, lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hq) he),?_⟩
    rw [show 1+(q-1)=q by ring, ← restricted_univ p k hq]
    apply H.moment p k x h hx hk q hq hu _ isClosed_univ
    intro z hz _
    rw [← (endpoints γ x (zero_lt_one.trans hq)).2]
    exact ha.monotoneOn hz ⟨hx.le,le_rfl⟩ hz.2

theorem relative_exp {v f g : ℕ → ℝ} {a b c : ℝ} (hv : Tendsto v atTop atTop)
    (hu : UpperRate v f b) (hl : LowerRate v g a) (hc : b < a+c) :
    ∀ᶠ n in atTop, f n ≤ exp (c * v n) * g n := by
  have he : 0 < (a+c-b)/2 := by linarith
  filter_upwards [hu _ he, hl _ he, hv.eventually_gt_atTop 0] with n hf hg hn
  refine hf.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hg (exp_pos _).le))
  rw [← exp_add]
  exact le_of_eq (congrArg exp (by ring))

def divergence (p : ℕ → ℝ) (k : ℕ → ℕ) (n : ℕ) :=
  Bias.symmKL (grid n).powerset (bern (grid n) (p n)) (fun W => Z W (k n))
    (tailProb p k n) (layerMoment p k 1 n)

theorem CountInputs.entropy_limit (H : CountInputs γ) (hg : 0 ≤ γ) (h : Regime p)
    (hx : 0 < x) (hs : 1 ≤ γ*x^2)
    (hk : Tendsto (fun n => (k n : ℝ) / scale p n) atTop (𝓝 x)) :
    Tendsto (fun n => divergence p k n / speed p n) atTop (𝓝 0) := by
  have hm := H.mean p k x h hx hk
  have hp := ((H.tail_rate hg h hx hs hk).log_limit h.speed_top).1
  refine Metric.tendsto_nhds.mpr ?_
  intro e he
  obtain ⟨θ,b,ht,hb,hu⟩ := H.small_excess hg h hx hs hk (show 0 < e/2 by positivity)
  filter_upwards [h.prob,h.speed_top.eventually_gt_atTop 0,hp,(hm.log_limit h.speed_top).1,
    relative_exp h.speed_top hu hm.1 hb] with n hv hv' hp' hm' hq
  have hw := fun W (_ : W ∈ (grid n).powerset) => bern_nonneg hv.1 hv.2 (grid n) W
  have heq : countMoment p k 0 n = tailProb p k n := congrFun (countMoment_zero p k) n
  have heq' : (∑ W ∈ (grid n).powerset, bern (grid n) (p n) W * (Z W (k n) : ℝ)) =
      layerMoment p k 1 n := by simp only [layerMoment,Real.rpow_one]
  have hn : 0 ≤ divergence p k n := Bias.symm_nonneg hw hp' hm'
  have hlim : θ * divergence p k n ≤ θ*(e/2) * speed p n :=
    Bias.symm_upper hw hp' hm' heq heq' ht hq
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hn hv'.le)]
  apply lt_of_le_of_lt _ (by linarith : e/2 < e)
  rw [div_le_iff₀ hv']
  rw [mul_assoc] at hlim
  exact le_of_mul_le_mul_left hlim ht

end
end RandomGrid
