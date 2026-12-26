import GlobalBudget

/-! Choose the depth independently of the tolerance, then amplify and fix both cutoffs. -/
namespace Conditioning.Bridges
open Filter Topology
open Finset Real Decouple Stein Slices Square RandomGrid
noncomputable section
open scoped Classical
variable {n K m : ℕ} {p : ℝ}
variable {c C d a b : ℝ} {U : Regions n} {R : Finset (Point n)}
variable {f : ℕ → List ℕ → ℝ}
variable {s S k B : ℕ} {δ A : ℝ}
variable {Y X : ℝ}

theorem choose_budget (hc : 0 < c) (C : ℝ) (hA : 0 < A) (hu : A ≤ 1)
    (hδ : 0 < δ) (h1 : δ ≤ 1) :
    ∃ (K : ℕ) (X Y : ℝ), Budget K c C A δ X Y := by
  have ht := lift_unbounded hc C
  obtain ⟨K,hk,hd,hl,ha⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((ht.eventually_ge_atTop 2).and ((ht.eventually_ge_atTop (1/δ)).and
      (ht.eventually_ge_atTop ((100000/A)^2))))).exists
  have hr : 100000 ≤ A*√(liftFloor K c C) := by
    rw [mul_comm,← div_le_iff₀ hA]
    exact (Real.le_sqrt (by positivity) (by linarith)).mpr ha
  have he : 1 ≤ δ*liftFloor K c C := by rw [mul_comm]; exact (div_le_iff₀ hδ).mp hl
  have hy : Tendsto (fun y : ℝ => 4*C*((K^2:ℕ):ℝ)*(82944*C/y)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ((tendsto_const_nhds (x := 82944*C)).div_atTop (show Tendsto (fun y : ℝ => y) atTop atTop from tendsto_id)).const_mul
        (4*C*((K^2:ℕ):ℝ))
  obtain ⟨Y,hY,haux⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (hy.eventually_lt_const (by positivity : 0 < δ^2))).exists
  have h0 : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ho := h0.mul_const (1+497664*C^2)
  rw [zero_mul] at ho
  have hu' := (((h0.mul_const Y).add_const (82944*C/Y)).const_mul (4*C*((K^2:ℕ):ℝ)))
  rw [zero_mul,zero_add] at hu'
  obtain ⟨X,hX,ho',ha'⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and ((ho.eventually_lt_const
      (by positivity : 0 < δ^2*(c/2))).and (hu'.eventually_lt_const haux))).exists
  exact ⟨K,X,Y,hk,hd,he,hr,hA.le,hu,hδ,h1,hX,hY,ho'.le,ha'.le⟩

theorem choose_tolerance (S k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 4098*δ < ε ∧ S * unitLoss S k δ δ < ε := by
  have h0 : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hs : Tendsto (fun x : ℝ => (S:ℝ) * unitLoss S k x x) (𝓝[>] 0) (𝓝 0) := by
    have hh : Continuous (fun x : ℝ => (S:ℝ) * unitLoss S k x x) := by
      unfold unitLoss
      fun_prop
    simpa [unitLoss] using (hh.tendsto (0:ℝ)).comp h0
  have ht := h0.const_mul 4098
  rw [mul_zero] at ht
  obtain ⟨δ,hδ,h1,h2,h3⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and ((h0.eventually_lt_const zero_lt_one).and
    ((ht.eventually_lt_const he).and (hs.eventually_lt_const he)))).exists
  exact ⟨δ,hδ,h1.le,h2,h3⟩

end
end Conditioning.Bridges
