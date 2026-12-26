import ScoreObservation
import OptimumJoint

/-! A directly applicable joint-law estimate for arbitrary partitions. -/
namespace Conditioning.Square
open Finset Real Filter Topology RandomGrid RandomGrid.Scan Decouple Stein
noncomputable section
open scoped Classical
variable {n : ℕ} {p c C d μ : ℝ} {x y : Point n}

theorem whole_mean (n : ℕ) (p : ℝ) :
    avg p univ (isolatedCount (triples n)) = regionMean (univ : Finset (Point n)) p := by
  rw [isolated_mean,potential_mean]

theorem whole_sd (n : ℕ) (p : ℝ) :
    isoSD (triples n) p = √(regionVariance (univ : Finset (Point n)) p) := by
  rw [isoSD,rms,whole_mean]
  congr 1
  simp only [avg,isolatedCount,regionVariance,univ_inter]
  exact sum_congr rfl fun _ _ => mul_comm ..

theorem score_joint (hn : 0 < n) (hc : 0 < c) (hd : c ≤ d) (hC : d ≤ C)
    (hu : d/n ≤ 1/2) {U : Regions n} (hs : U.Pairwise Disjoint) (hf : covered U = univ)
    (w : Score (Point n)) (hl : 0 < w.total (d/n))
    {h : ℕ → List ℕ → ℝ} (hh : ∀ i t, |h i t| ≤ 1) :
    |vectorGap (d/n) U M h| ≤ 5*(U.length * steinRate n c C) +
      penalty (w.total (d/n)) (w.cost (d/n)) (regionMean (univ : Finset (Point n)) (d/n))
        (√(regionVariance (univ : Finset (Point n)) (d/n))) (w.defect (d/n) M) := by
  have hp := hc.trans_le hd
  have ht : 0 < d/n := by positivity
  have he (s : Finset (Point n)) : (countsIn U s).sum = (iso (triples n) s).card := by
    rw [counts_sum hs,hf,number,univ_inter]
  have hm (s : Finset (Point n)) : residual s + (iso (triples n) s).card = M s :=
    (grid_maximum s).symm
  have hq := scored_transfer (triples n) w ht.le (by linarith) hl hm List.sum he
    (product_unit ht hu U) (residual_comparison hn hc hd hC hu hs) h hh
  rwa [whole_mean,whole_sd] at hq

end
end Conditioning.Square
