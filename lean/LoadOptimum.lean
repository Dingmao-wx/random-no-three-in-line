import ConflictMoves

/-! An energy criterion for arbitrary finite hypergraphs, with mixed edge sizes. -/
namespace Conditioning.Bridges
open Finset Real Decouple Stein Slices
noncomputable section
open scoped Classical
variable {α : Type*} [DecidableEq α] [Fintype α] {m K J B k S : ℕ}
variable {p a b c d t R δ A : ℝ}
variable (H : Finset (Finset α)) (r : Finset α → ℕ)
variable (w : Score α)
variable {U : List (Finset α)} {F : Finset α} {f : ℕ → List ℕ → ℝ}

structure LoadTest (m B k : ℕ) (p W D A δ : ℝ) : Prop where
  hp : 0 < p
  hu : p ≤ 1/2
  size : 16384 ≤ center α p
  level : m+1 = ⌊center α p⌋₊
  base : 0 < B
  width : center α p ≤ ((B:ℝ)^k)^2
  pos : 0 < δ
  cap : δ ≤ 1
  amp : 0 ≤ A
  limit : A ≤ 1
  round : 1+4098*p*center α p ≤ δ/2*√(center α p)
  lower : 2 ≤ D
  scale : 100000 ≤ A*√D
  mass : 0 < hMean H univ p
  gain : hMean H univ p * D ≤ w.total p
  weight : w.spread p ≤ w.total p * (δ/4096)^2
  potential : ∀ F, (freeWeight H F).spread p ≤ hMean H F p * (δ/4096)^2
  witness : 0 < W
  energy : slice univ m (loadEnergy H w) ≤ W
  ordinaryRank : 1024 * avg p univ (height r) ≤ ((m:ℝ)+1)*δ^2
  ordinaryLoss : actualLoss H m p ≤ ((m:ℝ)+1)*(δ^2/B)
  rank : 4*(rate α m)^2*(1024 * avg p univ (height r))*W ≤
    (gap H w p * δ^2)^2
  loss : 4*(rate α m)^2*(2048 * hMean H univ p)*W ≤
    (gap H w p * (δ^2/B))^2

variable {H r w} {W D : ℝ}

theorem load_family (ht : LoadTest H r w m B k p W D A δ)
    (hRank : RankOf H r) (hl : ∀ x, Legal H {x}) (he : ExtendsFree H w) :
    ListMoves H r m p (endpointPrice H w m p) (δ^2) (δ^2/B) ∧
    ChannelBounds H m B k p (endpointPrice H w m p) (δ^2) (δ^2/B) A δ := by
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
  constructor
  · refine ⟨ht.hu,hRank,hl,?_⟩
    intro V hs
    have hview := tally_display V.get (h_separate hs) (List.finRange V.length) List.mem_finRange
    exact ⟨⟨h₀,h₁,w,freeWeight H univ,sub_pos.mp hy,within hy (le_max_right ..),
      load_auxiliary H r w (tally V.get) hview hRank hl he h₀ h₁ ht.witness ht.energy
        (by positivity) (by positivity) ht.rank ht.loss,
      load_ordinary H r (tally V.get) hview h₁ (rank_mono H r hRank) (rank_unit H r hRank)
        (rank_delete H r hRank) ht.ordinaryRank ht.ordinaryLoss⟩⟩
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

theorem load_conditional (ht : LoadTest H r w m B k p W D A δ)
    (hRank : RankOf H r) (hl : ∀ x, Legal H {x}) (he : ExtendsFree H w)
    (hs : U.Pairwise Disjoint) (hlen : U.length ≤ S) :
    hDistance H r p (m+1) U ≤ S * unitLoss S k A δ := by
  obtain ⟨h₀,h₁⟩ := load_family ht hRank hl he
  exact moves_conditional h₀ h₁ hs hlen

theorem single_conditional (ht : LoadTest H r (singleScore H) m B k p W D A δ)
    (hRank : RankOf H r) (hl : ∀ x, Legal H {x})
    (hs : U.Pairwise Disjoint) (hlen : U.length ≤ S) :
    hDistance H r p (m+1) U ≤ S * unitLoss S k A δ :=
  load_conditional ht hRank hl (single_extends H) hs hlen

end
end Conditioning.Bridges
