import RandomGrid.FiniteDual

/-! The full restricted-moment upper bound with the dual variational
constant. No scan or density identification is assumed. -/
namespace RandomGrid.Directions
open Filter Topology Real Finset Coupling
noncomputable section
variable {p : ℕ → ℝ} {k b : ℕ → ℕ} {x q a : ℝ} {A : Set ℝ}

theorem dual_projection (h : Regime p) (hx : 0 < x)
    (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 x)) (hq : 1 < q) (hu : q ≤ 2) :
    ProjectionLower dualConstant p k x q hq :=
  finite_dual.2.2.2.1.projection h hx hk hq hu

theorem dual_bern_moment (h : Regime p) (hx : 0 < x)
    (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 x)) (hq : 1 < q) (hu : q ≤ 2)
    (ha : IsClosed A) (hb : ∀ z ∈ Set.Icc (0:ℝ) x, z/x ∈ A → Phi dualConstant x q z ≤ a) :
    UpperRate (speed p) (restrictedMoment p k A q) a :=
  finite_dual.2.2.2.1.upper h hx hk hq hu ha hb

theorem dual_fixed_moment (h : Regime p) (hf : FixedSize p b) (hx : 0 < x)
    (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 x)) (hq : 1 < q) (hu : q ≤ 2)
    (ha : IsClosed A) (hb : ∀ z ∈ Set.Icc (0:ℝ) x, z/x ∈ A → Phi dualConstant x q z ≤ a) :
    UpperRate (speed p) (fixedRestricted b k A q) a :=
  (finite_dual.2.2.2.1.ranks h hx hk hq hu).fixed_moment h hf hx hk hq hu ha hb

theorem dual_mean (h : Regime p) (hx : 0 < x)
    (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 x)) :
    UpperRate (speed p) (weightedCount p k) (rate dualConstant x) :=
  (finite_dual.2.2.2.1.ranks h hx hk (by norm_num : (1:ℝ)<2) le_rfl).mean_upper h

theorem dual_scan_to_count
    (scan : ∀ (p : ℕ → ℝ) (k : ℕ → ℕ) (x : ℝ), Regime p → 0 < x →
      Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 x) → ScanLower dualConstant p k x) :
    CountInputs dualConstant := finite_dual.2.2.2.1.count scan

end
end RandomGrid.Directions
