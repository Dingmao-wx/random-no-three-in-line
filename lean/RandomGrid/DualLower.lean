import RandomGrid.CollisionBound
import RandomGrid.OffsetBound

/-! A continuum-only sufficient condition for the projection lower bound.
All lattice and information estimates in this reduction are proved here. -/
namespace RandomGrid.Directions
open Real Finset Tagged Coupling Filter Topology
noncomputable section

def DualLower (γ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (T : Test) (B K : ℝ), Admissible T B K ∧
    ∀ x ∈ square, γ-ε ≤ potential T x - penalty T

theorem small_term (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, C/(n:ℝ)^2 ≤ unitCost n * ε := by
  filter_upwards [logN_top.eventually_gt_atTop (C/(6*ε))] with n hn
  rw [unitCost,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith [(div_lt_iff₀ (by positivity : 0 < 6*ε)).mp hn])
    (sq_nonneg _)

variable {γ : ℝ}

theorem DualLower.pointwise (h : DualLower γ) : PointwiseTest γ := by
  intro δ hd hu
  obtain ⟨T,B,K,ht,hl⟩ := h (δ/4) (by positivity)
  have hb := ht.bound
  have hc : 0 ≤ constant := by unfold constant; positivity
  refine ⟨3*constant*B^2 + δ/8,B,by positivity,hb,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),ht.uniform_site hd hu (by positivity : 0 < δ/8),
    small_term (offsetError B K) (by positivity : 0 < δ/8),
    small_term (1152*B^2) (by positivity : 0 < δ/2)] with n hn hsite hoff hcoll
  have hunit : 0 ≤ unitCost n := by
    have := logN_nn hn
    unfold unitCost
    positivity
  have hf : 0 ≤ 1-3*δ := by linarith
  refine ⟨family n δ,assign n δ T,ht.assigned hn,?_,?_,
    (ht.collision_error hn hd).trans hcoll⟩
  · intro x hx
    rw [coefficient_eq T x hx]
    have hx' := embed_mem x.1
    have ha := (abs_le.mp (hsite _ hx')).2
    have hv := (abs_le.mp (ht.potential_bound hx')).2
    have hh := mul_le_mul_of_nonneg_left hv (mul_nonneg hunit hf)
    have hh' := mul_le_of_le_one_left (show 0 ≤ 3*constant*B^2 by positivity)
      (by linarith : 1-3*δ ≤ 1)
    linarith only [ha,hh,mul_le_mul_of_nonneg_left hh' hunit]
  · intro x hx
    rw [coefficient_eq T x hx]
    have hx' := embed_mem x.1
    have ha := (abs_le.mp (hsite _ hx')).1
    have hv := mul_le_mul_of_nonneg_left (hl _ hx') (mul_nonneg hunit hf)
    have hr := mul_nonneg hunit (sq_nonneg δ)
    linarith only [ha,hv,hr,hoff,ht.offset_error hn hd hu]

theorem DualLower.projection (h : DualLower γ) {p : ℕ → ℝ} {k : ℕ → ℕ} {x q : ℝ}
    (hp : Regime p) (hx : 0 < x)
    (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 x)) (hq : 1 < q) (h2 : q ≤ 2) :
    ProjectionLower γ p k x q hq :=
  h.pointwise.bound.projection hp hx hk hq h2

theorem DualLower.count (h : DualLower γ)
    (scan : ∀ (p : ℕ → ℝ) (k : ℕ → ℕ) (x : ℝ), Regime p → 0 < x →
      Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 x) → ScanLower γ p k x) :
    CountInputs γ := h.pointwise.bound.count scan

end
end RandomGrid.Directions
