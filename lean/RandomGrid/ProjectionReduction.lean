import RandomGrid.Formula9

/-! Reduction of the single-rank upper estimate to the second inequality
in (10), with the actual G_i of the tilted exchangeable law. -/
namespace RandomGrid
open Filter Real Topology Finset Coupling Tagged
noncomputable section

def ProjectionLower (γ : ℝ) (p : ℕ → ℝ) (k : ℕ → ℕ) (x q : ℝ) (hq : 1 < q) :=
  ∀ (φ r : ℕ → ℕ), StrictMono φ → (∀ i, r i ≤ k (φ i)) →
    ∀ t ∈ Set.Icc (0:ℝ) 1, Tendsto (fun i => (r i:ℝ) / k (φ i)) atTop (𝓝 t) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ hs : 0 < fibreSum k q (φ i) (r i),
      (cost γ x q (t*x) - ε) * speed p (φ i) ≤
        totalInfo (grid_sub (n := φ i) (k := k (φ i))) grid_card hq hs

variable {p : ℕ → ℝ} {k : ℕ → ℕ} {γ x q : ℝ} {hq : 1 < q}

theorem ProjectionLower.entropy (hl : ProjectionLower γ p k x q hq) (h : Regime p)
    (hx : 0 < x) (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 x)) :
    EntropyUpper γ p k x q := by
  intro φ r hφ hr t ht ht' ε he
  have hd : 0 < ε/2 := by positivity
  have hsmall := ((layer_over_speed h hk).comp hφ.tendsto_atTop).const_mul (1+q)
  rw [mul_zero] at hsmall
  filter_upwards [hl φ r hφ hr t ht ht' _ hd,hsmall.eventually_lt_const hd,
    hφ.tendsto_atTop.eventually (h.layer_pos hx hk),hφ.tendsto_atTop.eventually_gt_atTop 0,
    (h.speed_top.comp hφ.tendsto_atTop).eventually_gt_atTop 0] with i h₁ h₂ h₃ hn hv
  intro hs
  have hpos : 0 < k (φ i) := by exact_mod_cast h₃
  simp only [Function.comp_apply, ← mul_div_assoc] at h₂ hv
  have h₄ := (div_lt_iff₀ hv).mp h₂
  have h₅ := grid_formula9 hn hpos (hr i) hq hs
  specialize h₁ hs
  unfold fibreSum at hs ⊢
  linarith only [h₁,h₄,h₅]

/-- Remaining analytical tasks before identification of the continuum constant. -/
structure EnergyInputs (γ : ℝ) : Prop where
  scan : ∀ (p : ℕ → ℝ) (k : ℕ → ℕ) (x : ℝ), Regime p → 0 < x →
    Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 x) → ScanLower γ p k x
  projection : ∀ (p : ℕ → ℝ) (k : ℕ → ℕ) (x : ℝ), Regime p → 0 < x →
    Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 x) →
    ∀ (q : ℝ) (hq : 1 < q), q ≤ 2 → ProjectionLower γ p k x q hq

theorem EnergyInputs.count (E : EnergyInputs γ) : CountInputs γ :=
  (gridInputs_of_estimates E.scan (fun p k x h hx hk q hq hu =>
    (E.projection p k x h hx hk q hq hu).entropy h hx hk)).count

end
end RandomGrid
