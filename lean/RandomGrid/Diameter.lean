import RandomGrid.RateGap

/-! Above the threshold the whole layer has small diameter, for both
the hit-conditioned law and the law weighted by the number of solutions. -/
namespace RandomGrid
open Finset Real Filter Topology Coupling
noncomputable section

def wide {n : ℕ} (k : ℕ) (δ : ℝ) (R : Finset (Point n)) : Prop :=
  ∃ X ∈ layer R k, ∃ Y ∈ layer R k, δ*k ≤ ((X \ Y).card : ℝ)

def wideMass (p : ℕ → ℝ) (k : ℕ → ℕ) (δ : ℝ) (n : ℕ) :=
  prob (grid n) (p n) (wide (k n) δ)

def sizeMass {n : ℕ} (p : ℝ) (k : ℕ) (A : Finset (Point n) → Prop) : ℝ := by
  classical
  exact ∑ R ∈ (grid n).powerset.filter A, bern (grid n) p R * (Z R k : ℝ)

theorem wide_hit {n k : ℕ} {δ : ℝ} {R : Finset (Point n)} (hw : wide k δ R) :
    k ≤ M R := by
  obtain ⟨X,hX,_⟩ := hw
  exact (hit_iff R k).mp (card_pos.mpr ⟨X,hX⟩)

theorem wide_inter (n k : ℕ) (p δ : ℝ) :
    prob (grid n) p (fun R => wide k δ R ∧ k ≤ M R) =
    prob (grid n) p (wide k δ) := by
  congr 1
  funext R
  exact propext ⟨And.left, fun hw => ⟨hw,wide_hit hw⟩⟩

variable {p : ℕ → ℝ} {k : ℕ → ℕ} {γ x δ q : ℝ}

theorem wide_bounds (h : Regime p) (hx : 0 < x)
    (hk : Tendsto (fun n => (k n : ℝ) / scale p n) atTop (𝓝 x))
    (hq : 1 < q) (δ : ℝ) :
    ∀ᶠ n in atTop, wideMass p k δ n ≤ sizeMass (n := n) (p n) (k n) (wide (k n) δ) ∧
      sizeMass (n := n) (p n) (k n) (wide (k n) δ) ≤
        restrictedMoment p k (Set.Iic (1-δ/2)) q n := by
  classical
  filter_upwards [h.prob, h.layer_pos hx hk] with n hp hkn
  have ha : (fun r : ℕ => (r:ℝ) / k n ∈ Set.Iic (1-δ/2)) = far (k n) δ := by
    funext r
    exact propext (div_le_iff₀ hkn)
  unfold wideMass sizeMass restrictedMoment
  rw [prob_bern, sum_filter, sum_filter, ha]
  constructor
  · apply sum_le_sum
    intro R _
    split
    next hw =>
      obtain ⟨X,hX,Y,hY,hd⟩ := hw
      exact le_mul_of_one_le_right (bern_nonneg hp.1 hp.2 _ _)
        (diameter_le_U (sub_nonneg.mpr hq.le) hX hY hd).1
    next => exact le_rfl
  · apply sum_le_sum
    intro R _
    have hb := bern_nonneg hp.1 hp.2 (grid n) R
    split
    next hw =>
      obtain ⟨X,hX,Y,hY,hd⟩ := hw
      exact mul_le_mul_of_nonneg_left (diameter_le_U (sub_nonneg.mpr hq.le) hX hY hd).2 hb
    next => exact mul_nonneg hb (U_nonneg _ _ _)

theorem CountInputs.diameter (H : CountInputs γ) (hg : 0 ≤ γ) (h : Regime p)
    (hx : 0 < x) (hs : 1 < γ*x^2)
    (hk : Tendsto (fun n => (k n : ℝ) / scale p n) atTop (𝓝 x)) (hd : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      0 < tailProb p k n ∧ 0 < layerMoment p k 1 n ∧
      wideMass p k δ n / tailProb p k n ≤ exp (-(c * speed p n)) ∧
      sizeMass (n := n) (p n) (k n) (wide (k n) δ) / layerMoment p k 1 n ≤ exp (-(c * speed p n)) := by
  obtain ⟨q,b,hq,hb,hu⟩ := H.right_gap hg h hx hs hk hd
  refine ⟨(rate γ x-b)/3, by linarith, ?_⟩
  filter_upwards [wide_bounds h hx hk hq δ,
    ratio_gap h.speed_top hu (H.tail_rate hg h hx hs.le hk).1 hb,
    ratio_gap h.speed_top hu (H.mean p k x h hx hk).1 hb] with n hw ht hm
  exact ⟨ht.1, hm.1, (div_le_div_of_nonneg_right (hw.1.trans hw.2) ht.1.le).trans ht.2,
    (div_le_div_of_nonneg_right hw.2 hm.1.le).trans hm.2⟩

end
end RandomGrid
