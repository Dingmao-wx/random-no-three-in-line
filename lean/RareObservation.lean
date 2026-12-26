import ScoreGrid

/-! When the expected number of isolates is small, the two ranks agree off a rare event. -/
namespace Conditioning.Square
open Finset Real Filter Topology RandomGrid RandomGrid.Scan Decouple Stein
noncomputable section
open scoped Classical
variable {n : ℕ} {p c C d μ : ℝ} {x y : Point n}

theorem rarely_different (hp : 0 ≤ p) (hu : p ≤ 1)
    (f : Finset (Point n) → ℕ → ℝ) (hf : ∀ s i, |f s i| ≤ 1) :
    |avg p univ (fun s => f s (M s)) - avg p univ (fun s => f s (residual s))| ≤
      2 * regionMean (univ : Finset (Point n)) p := by
  have ht := avg_linear p univ 2 0 (isolatedCount (triples n)) (fun _ => 0)
  simp only [zero_mul,add_zero,whole_mean] at ht
  rw [avg_sub,← ht]
  refine (avg_abs hp hu _).trans (avg_mono hp hu fun s _ => ?_)
  by_cases he : (iso (triples n) s).card = 0
  · have hh : M s = residual s := by rw [grid_maximum,he,add_zero]; rfl
    simp [hh,isolatedCount,he]
  have h : (1:ℝ) ≤ isolatedCount (triples n) s := Nat.cast_one (R := ℝ) ▸
    Nat.cast_le.mpr (Nat.one_le_iff_ne_zero.mpr he)
  refine (abs_sub ..).trans ((add_le_add (hf s _) (hf s _)).trans ?_)
  linarith

theorem rare_joint (hn : 0 < n) (hc : 0 < c) (hd : c ≤ d) (hC : d ≤ C)
    (hu : d/n ≤ 1/2) {U : Regions n} (hs : U.Pairwise Disjoint)
    {h : ℕ → List ℕ → ℝ} (hh : ∀ i t, |h i t| ≤ 1) :
    |vectorGap (d/n) U M h| ≤ U.length * steinRate n c C +
      4 * regionMean (univ : Finset (Point n)) (d/n) := by
  have hp := hc.trans_le hd
  have ht : 0 < d/n := by positivity
  have h₁ := rarely_different ht.le (by linarith)
    (fun s i => h i (countsIn U s)) (fun _ _ => hh _ _)
  have h₂ := rarely_different ht.le (by linarith)
    (fun _ : Finset (Point n) => fun i => poissonProduct (d/n) U (h i))
    (fun _ i => product_unit ht hu U _ (hh i))
  have h₃ := residual_comparison hn hc hd hC hu hs h hh
  unfold vectorGap
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith only [h₁,h₂,h₃]

theorem extend_regions {U : Regions n} (hs : U.Pairwise Disjoint) :
    let V := (univ \ covered U) :: U
    V.Pairwise Disjoint ∧ covered V = univ := by
  dsimp only
  rw [List.pairwise_cons,covered,sdiff_union_of_subset (subset_univ _)]
  exact ⟨⟨fun A ha => disjoint_left.mpr fun x hx h =>
    (mem_sdiff.mp hx).2 (covered_iff.mpr ⟨A,ha,h⟩),hs⟩,rfl⟩

theorem extend_gap (p : ℝ) (U : Regions n)
    (h : ℕ → List ℕ → ℝ) :
    vectorGap p ((univ \ covered U) :: U) M (fun i t => h i t.tail) = vectorGap p U M h := by
  let R := univ \ covered U
  have he (a : ℝ) : Stein.mean (regionMean R p) (fun _ => a) = a := by
    simpa [Stein.mean] using ((poisson_total (regionMean R p)).mul_right a).tsum_eq
  simp only [vectorGap,countsIn,List.map_cons,List.tail_cons,poissonProduct,R] at *
  simp_rw [he]

end
end Conditioning.Square
