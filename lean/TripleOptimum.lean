import ResetMoments
import SingleConflict

/-! A finite conditional product-Poisson criterion. For triples the witness
second moment involves only the free score, even with a much larger arrival rate. -/
namespace Conditioning.Bridges
open Finset Real Decouple Stein Slices
noncomputable section
open scoped Classical
variable {α : Type*} [DecidableEq α] [Fintype α] {m K J B k S : ℕ}
variable {p a b c d t R δ A : ℝ}
variable (H : Finset (Finset α)) (r : Finset α → ℕ)
variable {G : Links α K} {w v : Score α}
variable {U : List (Finset α)} {F : Finset α} {f : ℕ → List ℕ → ℝ}

variable {H r} {D : ℝ}

set_option maxHeartbeats 800000 in
theorem moment_conditional (ht : MomentTest H r w v m K B k p R D A δ)
    (hRank : RankOf H r) (hl : ∀ x, Legal H {x})
    (he : ExtendsFree H w) (G : Links α K) (hg : Detects H G w) (hv : Resets G w v)
    (L : Links α J) (hd : Detects H L (white α)) (hr : ∀ y, row L y ≤ R)
    (hs : U.Pairwise Disjoint) (hlen : U.length ≤ S) :
    hDistance H r p (m+1) U ≤ S * unitLoss S k A δ := by
  obtain ⟨h₀,h₁⟩ := exact_levels ht.hp.le ht.hu ht.size ht.level
  have hμ := ht.mass
  have hL : 2*hMean H univ p ≤ w.total p := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left ht.lower hμ.le).trans ht.gain
  have hx : (freeWeight H univ).total p ≤ w.total p := by
    change hMean H univ p ≤ _
    linarith
  have hy : 0 < gap H w p := by
    change 0 < w.total p - hMean H univ p
    linarith
  have hδ := ht.pos
  have hB := ht.base
  obtain ⟨d,hd',hfail⟩ := eliminate_cutoff h₁ G.pos ht.witness (by positivity :
    0 < gap H w p*δ^2) ht.rank
  obtain ⟨t,ht',hloss⟩ := eliminate_cutoff h₁ G.pos ht.witness (by positivity :
    0 < gap H w p*(δ^2/B)) ht.loss
  have data : ResetData H r G w v m p R d t (endpointPrice H w m p) (δ^2) (δ^2/B) :=
    ⟨h₀,h₁,hRank,hl,he,hg,hv,hy,hd',ht',within hy (le_max_right ..),hfail,hloss,
      ht.ordinaryRank,ht.ordinaryLoss⟩
  refine reset_conditional (B := B) data L hd hr ?_ hs hlen
  have hn : 0 < center α p := by linarith [ht.size]
  have hw := score_scale w ht.hp ht.hu ht.level hn hδ ht.cap ht.round ht.weight
  have hu (Y : Finset α) := score_scale (freeWeight H Y) ht.hp ht.hu ht.level hn hδ ht.cap
    ht.round (ht.potential Y)
  refine ⟨ht.hp,hB,le_max_left ..,sq_nonneg _,by positivity,le_rfl,
    (div_mul_cancel₀ _ (by positivity : (B:ℝ) ≠ 0)).le,ht.amp,ht.limit,
    hδ,ht.cap,?_,?_,fun Y _ => (hu Y).1,fun Y _ => (hu Y).2⟩
  · intro Y _
    exact amplify_bound hμ (below_whole H Y ht.hp.le (by linarith [ht.hu]))
      ht.lower ht.gain ht.amp ht.scale (link_bound hw (hu univ) ht.cap hx)
  · intro Y _
    exact (total_ceiling (freeWeight H Y) ht.hp.le (by linarith [ht.hu])).trans ht.width

omit [DecidableEq α] in
theorem row_codegree (G : Links α K) (y : α) : row G y ≤ (Fintype.card α:ℝ)*K := by
  rw [row,← card_univ,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum (fun z _ => Nat.cast_le.mpr (G.size y z))

theorem triple_optimum (h : TripleSystem H K) (hr : RankOf H r)
    (ht : MomentTest H r (singleScore H) (freeWeight H univ) m K B k p
      ((Fintype.card α:ℝ)*K) D A δ)
    (hs : U.Pairwise Disjoint) (hlen : U.length ≤ S) :
    hDistance H r p (m+1) U ≤ S * unitLoss S k A δ :=
  moment_conditional ht hr (triple_legal H h) (single_extends H)
    (tripleLinks H h) (triple_detect H _ h) (triple_reset H h)
    (tripleLinks H h) (triple_detect H _ h) (row_codegree _) hs hlen

end
end Conditioning.Bridges
