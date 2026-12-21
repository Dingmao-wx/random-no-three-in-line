import RandomGrid.EarlySum
import RandomGrid.Cut
import RandomGrid.ProjectionReduction

/-! A deterministic test estimate for arbitrary subprobabilities on the grid.
It contains no prefix laws, information costs or sampling parameters. -/
namespace RandomGrid
open Finset Real Filter Topology Tagged Coupling
noncomputable section

def unitCost (n : ℕ) := 6 * logN n / (n:ℝ)^2

def TestBound (γ : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1/4 → ∃ B U : ℝ, 0 < B ∧ 0 ≤ U ∧
    ∀ᶠ n in atTop, ∀ w : Letter n → ℝ, (∀ x, 0 ≤ w x) →
      (∑ x ∈ alphabet (grid n), w x) ≤ 1 →
      ∃ (I : Finset PrimitiveLine) (u : PrimitiveLine → ℝ),
        (∀ d ∈ I, u d ∈ Set.Icc (0:ℝ) (U*(n:ℝ)^(-(1:ℝ)-δ))) ∧
        (∀ x ∈ alphabet (grid n), coefficient I (PrimitiveLine.sites n) u x ≤ unitCost n * B) ∧
        unitCost n * ((1-3*δ)*γ*(∑ x ∈ alphabet (grid n), w x)^3 - δ) ≤
          testSum I (PrimitiveLine.sites n) u (exp (δ*logN n)/(grid n).card) w

def redScale (q t : ℝ) := 1 - (1-q^(-(1/3:ℝ)))*t

def testCost (γ q δ U : ℝ) (n k : ℕ) (t : ℝ) :=
  q*(1-δ)^2 * ((((cut δ k+2).choose 3:ℝ) * unitCost n) *
    ((1-3*δ)*γ*(redScale q t)^3 - 2*δ) -
    (288*U/offCost δ)*((k:ℝ)^2 * (n:ℝ)^(-(1:ℝ)-δ) * log (2*((grid n).card:ℝ)))) - 2*k

variable {p : ℕ → ℝ} {k : ℕ → ℕ} {x γ q C δ : ℝ}

theorem TestBound.finite (H : TestBound γ) (h : Regime p) (hx : 0 < x)
    (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 x))
    (hq : 1 < q) (h2 : q ≤ 2) (hC : 0 ≤ C) (hd : 0 < δ) (hu : δ < 1/4) :
    ∃ U : ℝ, ∀ᶠ n in atTop, ∀ r ≤ k n, ∀ hs : 0 < fibreSum k q n r,
      totalInfo (grid_sub (n := n) (k := k n)) grid_card hq hs ≤ C * speed p n →
      testCost γ q δ U n (k n) ((r:ℝ)/k n) ≤
        totalInfo (grid_sub (n := n) (k := k n)) grid_card hq hs := by
  obtain ⟨B,U,hB,hU,ht⟩ := H δ hd hu
  have hδ : δ < 1 := by linarith
  refine ⟨U,?_⟩
  filter_upwards [ht, h.cut_fit hx hk hd hδ,heavy_vanish h hx hk hd hC (div_pos hd hB),
    eventually_gt_atTop (0:ℕ),logN_top.eventually_gt_atTop 0] with n htest hm hl hn hn'
  intro r hr hs hinfo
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
  rw [initial_mass hq hs hk'] at ha
  have hrem : ∀ i < cut δ (k n), removed hq hs (δ*logN n) i ≤ δ/B := by
    intro i hi
    exact (hl r i q hq hs h2 hr (le_trans (by exact_mod_cast hi.le) (cut_le hδ (k n))) hinfo).le
  have hh := early_sum (PrimitiveLine.family n I) hq h2 hs hn hr hm hd hδ u
    (by positivity : 0 ≤ U*(n:ℝ)^(-(1:ℝ)-δ)) hI
    (by unfold unitCost; positivity : 0 ≤ unitCost n*B) hcoeff ha hrem
  refine le_trans (le_of_eq ?_) hh
  unfold testCost redScale
  rw [mul_assoc (unitCost n) B (δ/B),mul_div_cancel₀ _ hB.ne']
  ring

end
end RandomGrid
