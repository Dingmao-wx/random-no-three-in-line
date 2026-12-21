import RandomGrid.FixedTail
import RandomGrid.Planting

/-! Conditional and planted diameter, and the symmetric KL limit
for the law of a uniform fixed-size sample. -/
namespace RandomGrid
open Filter Finset Topology Real Coupling
noncomputable section

def fixedSizeMass {n : ℕ} (b k : ℕ) (A : Finset (Point n) → Prop) : ℝ := by
  classical
  exact ∑ W ∈ ((grid n).powersetCard b).filter A, fixed (grid n) b W * (Z W k:ℝ)

variable {p : ℕ → ℝ} {B k : ℕ → ℕ} {x q γ δ : ℝ}

theorem fixed_planted_event (hf : FixedSize p B) (h : Regime p)
    (hk : Tendsto (fun n => (k n : ℝ) / scale p n) atTop (𝓝 x)) :
    ∀ᶠ n in atTop, ∀ (A : Finset (Point n) → Prop) [DecidablePred A],
      (∑ W ∈ ((grid n).powersetCard (B n)).filter A,
        planted (k n) (fixed (grid n) (B n)) ((grid n).powersetCard (B n)) W) =
      fixedSizeMass (B n) (k n) A / fixedMean B k n := by
  filter_upwards [hf,hf.layer_small h hk] with n hn hkn
  intro A _
  simp only [planted_fixed hn.2.1 (by omega : k n ≤ B n),Bias.plant,Bias.collect_div]
  unfold fixedSizeMass fixedMean
  congr 2
  ext W
  simp only [mem_filter]

theorem fixed_wide_bounds (h : Regime p) (hx : 0 < x)
    (hk : Tendsto (fun n => (k n : ℝ) / scale p n) atTop (𝓝 x))
    (hq : 1 < q) (δ : ℝ) :
    ∀ᶠ n in atTop, fixedProb (n := n) (B n) (wide (k n) δ) ≤ fixedSizeMass (n := n) (B n) (k n) (wide (k n) δ) ∧
      fixedSizeMass (n := n) (B n) (k n) (wide (k n) δ) ≤
        fixedRestricted B k (Set.Iic (1-δ/2)) q n := by
  classical
  filter_upwards [h.prob, h.layer_pos hx hk] with n hp hkn
  have ha : (fun r : ℕ => (r:ℝ) / k n ∈ Set.Iic (1-δ/2)) = far (k n) δ := by
    funext r
    exact propext (div_le_iff₀ hkn)
  unfold fixedSizeMass fixedRestricted
  rw [fixedProb_sum, sum_filter, ha]
  constructor
  · apply sum_le_sum
    intro R _
    split
    next hw =>
      obtain ⟨X,hX,Y,hY,hd⟩ := hw
      exact le_mul_of_one_le_right (by unfold fixed; positivity)
        (diameter_le_U (sub_nonneg.mpr hq.le) hX hY hd).1
    next => exact le_rfl
  · apply sum_le_sum
    intro R _
    have hb : 0 ≤ fixed (grid n) (B n) R := by unfold fixed; positivity
    split
    next hw =>
      obtain ⟨X,hX,Y,hY,hd⟩ := hw
      exact mul_le_mul_of_nonneg_left (diameter_le_U (sub_nonneg.mpr hq.le) hX hY hd).2 hb
    next => exact mul_nonneg hb (U_nonneg _ _ _)

theorem CountInputs.fixed_diameter (H : CountInputs γ) (hg : 0 ≤ γ) (hf : FixedSize p B) (h : Regime p)
    (hx : 0 < x) (hs : 1 < γ*x^2)
    (hk : Tendsto (fun n => (k n : ℝ) / scale p n) atTop (𝓝 x)) (hd : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      0 < fixedTail B k n ∧ 0 < fixedMean B k n ∧
      fixedProb (n := n) (B n) (wide (k n) δ) / fixedTail B k n ≤ exp (-(c * speed p n)) ∧
      fixedSizeMass (n := n) (B n) (k n) (wide (k n) δ) / fixedMean B k n ≤ exp (-(c * speed p n)) := by
  obtain ⟨q,b,hq,hb,hu⟩ := H.right_gap hg h hx hs hk hd
  refine ⟨(rate γ x-b)/3, by linarith, ?_⟩
  filter_upwards [fixed_wide_bounds h hx hk hq δ,
    ratio_gap h.speed_top (hf.restricted h hu) (H.fixed_tail_rate hg hf h hx hs.le hk).1 hb,
    ratio_gap h.speed_top (hf.restricted h hu) (H.fixed_mean hf h hx hk).1 hb] with n hw ht hm
  exact ⟨ht.1, hm.1, (div_le_div_of_nonneg_right (hw.1.trans hw.2) ht.1.le).trans ht.2,
    (div_le_div_of_nonneg_right hw.2 hm.1.le).trans hm.2⟩

def fixedDivergence (B : ℕ → ℕ) (k : ℕ → ℕ) (n : ℕ) :=
  Bias.symmKL ((grid n).powersetCard (B n)) (fixed (grid n) (B n)) (fun W => Z W (k n))
    (fixedTail B k n) (fixedMean B k n)

theorem CountInputs.fixed_entropy_limit (H : CountInputs γ) (hg : 0 ≤ γ) (hf : FixedSize p B) (h : Regime p)
    (hx : 0 < x) (hs : 1 ≤ γ*x^2)
    (hk : Tendsto (fun n => (k n : ℝ) / scale p n) atTop (𝓝 x)) :
    Tendsto (fun n => fixedDivergence B k n / speed p n) atTop (𝓝 0) := by
  have hm := H.fixed_mean hf h hx hk
  have hp := ((H.fixed_tail_rate hg hf h hx hs hk).log_limit h.speed_top).1
  refine Metric.tendsto_nhds.mpr ?_
  intro e he
  obtain ⟨θ,b,ht,hb,hu⟩ := H.small_excess hg h hx hs hk (show 0 < e/2 by positivity)
  filter_upwards [h.prob,h.speed_top.eventually_gt_atTop 0,hp,(hm.log_limit h.speed_top).1,
    relative_exp h.speed_top (hf.avg_upper h (F := fun n W => (Z W (k n):ℝ)^(1+θ))
      (fun _ _ => by positivity) hu) hm.1 hb] with n hv hv' hp' hm' hq
  have hw := fun W (_ : W ∈ ((grid n).powersetCard (B n))) => (show 0 ≤ fixed (grid n) (B n) W by unfold fixed; positivity)
  have heq : fixedMoment B k 0 n = fixedTail B k n := congrFun (fixedMoment_zero B k) n
  have heq' : (∑ W ∈ ((grid n).powersetCard (B n)), fixed (grid n) (B n) W * (Z W (k n) : ℝ)) =
      fixedMean B k n := rfl
  have hn : 0 ≤ fixedDivergence B k n := Bias.symm_nonneg hw hp' hm'
  have hlim : θ * fixedDivergence B k n ≤ θ*(e/2) * speed p n :=
    Bias.symm_upper hw hp' hm' heq heq' ht hq
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hn hv'.le)]
  apply lt_of_le_of_lt _ (by linarith : e/2 < e)
  rw [div_le_iff₀ hv']
  rw [mul_assoc] at hlim
  exact le_of_mul_le_mul_left hlim ht

end
end RandomGrid
