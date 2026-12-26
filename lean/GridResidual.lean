import GridLabel

/-! Actual square grid at size floor(d*n), uniformly for d in a compact
positive interval. The residual rank is the optimum on the nonisolated core. -/
namespace Conditioning.Bridges
open Filter Topology Finset Real Decouple Stein Slices
noncomputable section
open scoped Classical
open Square RandomGrid
variable {n K m B k S : ℕ} {c C d p a b δ A X Y R : ℝ}
variable {U : Regions n} {ψ : List ℕ → ℤ}

def labelTV (d : ℝ) (U : Regions n) (r : Finset (Point n) → ℕ) :=
  sliceTV ⌊d*n⌋₊ r (countsIn U) (fun D => poissonProduct (d/n) U (Stein.event D))

theorem grid_poisson (U : Regions n) (p : ℝ) :
    hProduct (triples n) p U = poissonProduct p U := by
  induction U with
  | nil => rfl
  | cons F U ih =>
    funext f
    rw [hProduct,poissonProduct,hMean,free_total,ih]

theorem grid_label_tv (U : Regions n) (r : Finset (Point n) → ℕ) (d : ℝ) :
    labelTV d U r = hDistance (triples n) r (d/n) ⌊d*n⌋₊ U := by
  rw [labelTV,hDistance,grid_poisson]
  rfl

theorem small_correction (S k : ℕ) (hR : 0 < R) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ correctedPrice S k R δ δ < ε := by
  let x := ε / (10+2*R)
  have hx : 0 < x := by unfold x; positivity
  have he : x * (10+2*R) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨δ,hδ,h1,hs,hu⟩ := choose_tolerance S k hx
  have h2 : δ^2 ≤ δ := by nlinarith
  have h3 := mul_le_mul_of_nonneg_left (show δ ≤ x by linarith) hR.le
  refine ⟨δ,hδ,h1,max_lt ?_ ?_⟩
  · linarith only [hs,he,hx,mul_pos hR hx]
  · linarith only [hu,hs,he,hx,h2,h3]

theorem grid_offsets (hc : 0 < c) (C : ℝ) (S : ℕ) (hR : 0 < R)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ d ∈ Set.Icc c C, ∀ U : Regions n, U.Pairwise Disjoint →
      U.length ≤ S → ∀ ψ : List ℕ → ℤ, OffsetLip R ψ → ∀ readout : ℤ → ℕ,
      ∃ E < ε, JointBound (triples n) (adjusted (triples n) M U ψ readout) (d/n) ⌊d*n⌋₊ U E := by
  by_cases hC : 0 < C
  case neg =>
    exact Eventually.of_forall fun _ _ hd => False.elim (hC ((hc.trans_le hd.1).trans_le hd.2))
  obtain ⟨k,hk⟩ := choose_depth hc
  obtain ⟨δ,hδ,h1,hs⟩ := small_correction S k hR hε
  obtain ⟨K,X,Y,h⟩ := choose_budget hc C hδ h1 hδ h1
  filter_upwards [eventual_global hc hC K hk hδ h.x] with n hg d hd U hu hl ψ hψ f
  exact ⟨_,hs,grid_corrected hc hd.1 hd.2 h (hg d hd) hu hl hR hψ f⟩

theorem uniform_grid_labels (hc : 0 < c) (C : ℝ) (S : ℕ) (hR : 0 < R)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ d ∈ Set.Icc c C, ∀ U : Regions n, U.Pairwise Disjoint →
      U.length ≤ S → ∀ ψ : List ℕ → ℤ, OffsetLip R ψ → ∀ readout : ℤ → ℕ,
      labelTV d U (adjusted (triples n) M U ψ readout) < ε := by
  filter_upwards [grid_offsets hc C S hR hε] with n hn d hd U hu hl ψ hψ f
  obtain ⟨E,he,h⟩ := hn d hd U hu hl ψ hψ f
  rw [grid_label_tv]
  exact (joint_distance h).trans_lt he

theorem uniform_grid_residual (hc : 0 < c) (C : ℝ) (S : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ d ∈ Set.Icc c C, ∀ U : Regions n, U.Pairwise Disjoint →
      U.length ≤ S → labelTV d U Square.residual < ε := by
  filter_upwards [grid_offsets hc C (S+1) zero_lt_one hε] with n hn d hd U hu hl
  have hlen : (completeRegions U).length ≤ S+1 := by simpa [completeRegions] using hl
  obtain ⟨E,he,h⟩ := hn d hd _ (complete_disjoint hu) hlen _ total_lip Int.toNat
  rw [grid_label_tv,← grid_remaining]
  exact (remaining_bound hu h).trans_lt he

theorem grid_residual_growth (hc : 0 < c) (C : ℝ) :
    ∃ s : ℕ → ℕ, Monotone s ∧ Tendsto s atTop atTop ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ d ∈ Set.Icc c C,
        ∀ U : Regions n, U.Pairwise Disjoint → U.length ≤ s n → labelTV d U Square.residual < ε := by
  have h (i : ℕ) := eventually_atTop.mp
    (uniform_grid_residual hc C i (by positivity : (0:ℝ) < 1/((i:ℝ)+1)))
  choose T hT using h
  let P := fun n i : ℕ => i = 0 ∨ T i ≤ n
  let s := fun n : ℕ => Nat.findGreatest (P n) n
  have hs (n : ℕ) : P n (s n) :=
    Nat.findGreatest_spec (Nat.zero_le n) (show P n 0 from Or.inl rfl)
  have hm : Monotone s := by
    intro m n hmn
    refine Nat.le_findGreatest ((Nat.findGreatest_le m).trans hmn) ?_
    exact (hs m).imp_right (fun h => h.trans hmn)
  have ht : Tendsto s atTop atTop := by
    refine tendsto_atTop.2 (fun i => ?_)
    filter_upwards [eventually_ge_atTop i,eventually_ge_atTop (T i)] with n hn hi
    exact Nat.le_findGreatest hn (show P n i from Or.inr hi)
  refine ⟨s,hm,ht,?_⟩
  intro ε he
  have hv := tendsto_one_div_add_atTop_nhds_zero_nat.comp ht
  filter_upwards [hv.eventually_lt_const he,ht.eventually_ge_atTop 1] with n hn hi d hd U hu hl
  have htn : T (s n) ≤ n := (hs n).resolve_left (by omega)
  exact (hT (s n) n htn d hd U hu hl).trans hn

end
end Conditioning.Bridges
