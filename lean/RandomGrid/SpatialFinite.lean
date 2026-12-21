import RandomGrid.SpatialBound

/-! Integrate a prescribed spatial test into the information bound. -/
namespace RandomGrid.Directions
open Finset Real Filter Topology Tagged Coupling
noncomputable section
variable {p : ℕ → ℝ} {k : ℕ → ℕ} {x γ q C δ B K : ℝ} {T : Test}

theorem Admissible.finite_test (hT : Admissible T B K) (h : Regime p) (hx : 0 < x)
    (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 x))
    (hq : 1 < q) (h2 : q ≤ 2) (hC : 0 ≤ C) (hd : 0 < δ) (hu : δ < 1/4) (γ : ℝ) :
    ∃ U : ℝ, ∀ᶠ n in atTop, ∀ r ≤ k n, ∀ hs : 0 < fibreSum k q n r,
      redScale q ((r:ℝ)/k n)*(γ-δ/4) ≤ tally (initial (gridLaw hq hs) q) (payoff T) →
      totalInfo (grid_sub (n := n) (k := k n)) grid_card hq hs ≤ C * speed p n →
      testCost γ q δ U n (k n) ((r:ℝ)/k n) ≤
        totalInfo (grid_sub (n := n) (k := k n)) grid_card hq hs := by
  obtain ⟨D,U,hD,hU,ht⟩ := hT.spatial hd hu γ
  have hδ : δ < 1 := by linarith
  refine ⟨U,?_⟩
  filter_upwards [ht,h.cut_fit hx hk hd hδ,heavy_vanish h hx hk hd hC (div_pos hd hD),
    eventually_gt_atTop (0:ℕ),logN_top.eventually_gt_atTop 0] with n htest hm hl hn hn'
  intro r hr hs hp hinfo
  unfold fibreSum at hs
  let L := gridLaw hq hs
  have hk' : 0 < k n := by omega
  have hw : ∀ x, 0 ≤ initial L q x := fun x => mul_nonneg (L.nn _) (factor_range hq x).1
  have hmass : ∑ x ∈ alphabet (grid n), initial L q x ≤ 1 := by
    have ht' := L.children 0 hk' [] (by simp [words])
    rw [L.root] at ht'
    exact le_trans (sum_le_sum (fun x _ =>
      mul_le_of_le_one_right (L.nn [x]) (factor_range hq x).2)) ht'.le
  obtain ⟨I,u,hI,hcoeff,ha⟩ := htest (initial L q) hw hmass
    (by rw [initial_mass hq hs hk']; exact hp)
  rw [initial_mass hq hs hk'] at ha
  have hrem : ∀ i < cut δ (k n), removed hq hs (δ*logN n) i ≤ δ/D := by
    intro i hi
    exact (hl r i q hq hs h2 hr (le_trans (by exact_mod_cast hi.le) (cut_le hδ (k n))) hinfo).le
  have hh := early_sum (PrimitiveLine.family n I) hq h2 hs hn hr hm hd hδ u
    (by positivity : 0 ≤ U*(n:ℝ)^(-(1:ℝ)-δ)) hI
    (by unfold unitCost; positivity : 0 ≤ unitCost n*D) hcoeff ha hrem
  refine le_trans (le_of_eq ?_) hh
  unfold testCost redScale
  rw [mul_assoc (unitCost n) D (δ/D),mul_div_cancel₀ _ hD.ne']
  ring

end
end RandomGrid.Directions
