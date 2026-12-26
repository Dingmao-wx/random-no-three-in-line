import ShortComparison
import ShortWitness
import ReleaseError
import RareObservation

/-! Finite estimate for observation of the optimum via a fixed line cutoff. -/
namespace Conditioning.Square
open Finset Real Filter Topology RandomGrid RandomGrid.Scan Decouple Stein
noncomputable section
open scoped Classical
variable {n : ℕ} {p c C d μ : ℝ} {x y : Point n} (K : ℕ)

variable {δ t : ℝ}

theorem short_rank_loss (hk : 0 < K) (hn : 0 < n) (hd : 0 < d) (hC : d ≤ C)
    (hu : d/n ≤ 1/2) (hp : d/n ≤ δ) (ht : 0 < t)
    (hb : 3*(K:ℝ)*C^2 ≤ t*δ)
    (hr : d/n*K*rankMean (M (n := n)) (d/n)*t ≤ δ)
    (hl : 1 ≤ (longScore K n).total (d/n))
    (hv : (longScore K n).spread (d/n) ≤ (longScore K n).total (d/n)) :
    (longScore K n).defect (d/n) M ≤ 3*δ*(longScore K n).total (d/n) := by
  have ha : (Fintype.card (Point n):ℝ) * (d/n)^2 ≤ C^2 := by
    rw [show (Fintype.card (Point n):ℝ) = (n:ℝ)^2 by
      simp [Point,Fintype.card_prod,sq],← mul_pow,mul_div_cancel₀ _ (by positivity)]
    exact pow_le_pow_left₀ hd.le hC 2
  have hL := zero_lt_one.trans_le hl
  exact (rank_loss _ _ _ (short_certificate K n hk) (by positivity : 0 ≤ d/n)
    (by linarith) (mul_pos ht hL)).trans
      (release_block (Nat.cast_nonneg K) ht (Nat.cast_nonneg _) hl hv hp ha hb hr)

theorem short_partition (hk : 0 < K) (hn : K ≤ n) (hc : 0 < c) (hd : c ≤ d) (hC : d ≤ C)
    (hu : d/n ≤ 1/2) (hδ : 0 < δ) (hd' : δ ≤ 1) (hp : d/n ≤ δ)
    (ha : (1 + 1/δ)/δ^2 ≤ liftFloor K c C)
    (hv : releaseRate (K^2) n c C ≤ 1) (hV : varRate n c C ≤ 1)
    (ht : 0 < t) (hb : 3*(↑(K^2):ℝ)*C^2 ≤ t*δ)
    (hr : d/n*↑(K^2)*rankMean (M (n := n)) (d/n)*t ≤ δ)
    {U : Regions n} (hs : U.Pairwise Disjoint) (hf : covered U = univ)
    {h : ℕ → List ℕ → ℝ} (hh : ∀ i l, |h i l| ≤ 1) :
    |vectorGap (d/n) U M h| ≤ 5*(U.length * steinRate n c C) + 62*δ := by
  have h₀ := hk.trans_le hn
  have hd₀ := hc.trans_le hd
  let W := (univ : Finset (Point n))
  rcases le_total (regionMean W (d/n)) δ with hm|hm
  · have hz : 0 ≤ (U.length:ℝ) * steinRate n c C := by unfold steinRate; positivity
    refine (rare_joint h₀ hc hd hC hu hs hh).trans ?_
    unfold W at hm
    linarith only [hz,hm,hδ]
  obtain ⟨hl,hml⟩ := scale_release hδ hd' hm ha (total_lift K hk hn hc hd hC hu)
  have hw := zero_lt_one.trans_le hl
  have h₁ := (release_variance (K^2) h₀ hc hd hC hu).trans
    (mul_le_of_le_one_right hw.le hv)
  have h₂ := short_rank_loss (K^2) (by positivity) h₀ hd₀ hC hu hp ht hb hr hl h₁
  have h₃ : regionVariance W (d/n) ≤ 2 * regionMean W (d/n) := by
    have he := (abs_le.mp (regional_bound W h₀ hc hd hC hu)).2
    linarith only [he,mul_le_of_le_one_right (hδ.le.trans hm) hV]
  exact (score_joint h₀ hc hd hC hu hs hf _ hw hh).trans (add_le_add le_rfl
    (release_penalty hδ hd' hl hml h₁ h₃ h₂ (hδ.le.trans hm)))

end
end Conditioning.Square
