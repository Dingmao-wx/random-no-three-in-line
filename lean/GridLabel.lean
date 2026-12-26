import CorrectedRank
import UniformOptimum

/-! The square-grid moves and channel estimates in the common interface. -/
namespace Conditioning.Bridges
open Filter Topology Finset Real Decouple Stein Slices
noncomputable section
open scoped Classical
open Square RandomGrid
variable {n K m B k S : ℕ} {c C d p a b δ A X Y R : ℝ}
variable {U : Regions n} {ψ : List ℕ → ℤ}

theorem grid_family (hc : 0 < c) (hd : c ≤ d) (hC : d ≤ C)
    (h : Budget K c C A δ X Y) (g : Global n K B k c C d δ X)
    (hm : m+1 = ⌊d*n⌋₊) (ht : δ ≤ allMean n (d/n)) :
    ∃ x y z : ℝ, ListMoves (triples n) M m (d/n) x y z ∧
      ChannelBounds (triples n) m B k (d/n) x y z A δ := by
  obtain ⟨a,b,ha,hb,t⟩ := scale_global hc hd hC h g hm ht
  have hn := g.hn
  have hk := h.hk
  have hp : 0 < d/n := by have := hc.trans_le hd; positivity
  have he := center_exact hn d
  obtain ⟨h₀,h₁⟩ := exact_levels hp.le g.hu (he.symm ▸ g.size)
    (show m+1 = ⌊center (Point n) (d/n)⌋₊ by rwa [he])
  refine ⟨endpointPrice (triples n) (longScore (K^2) n) m (d/n),
    rankPrice (triples n) M (longScore (K^2) n) (K^2) m (d/n) a,
    isolatePrice (triples n) (longScore (K^2) n) (K^2) m (d/n) (rowBound n) b,
    ⟨g.hu,grid_rank n,grid_singleton,?_⟩,
    ⟨hp,g.hB,le_max_left ..,le_max_left ..,le_max_left ..,t.rank,t.isolate,h.hA,h.uA,
      h.pos,h.cap,?_,?_,?_,?_⟩⟩
  · intro V hs
    exact ⟨prices (triples n) M (longScore (K^2) n) V.get (List.finRange V.length) (grid_rank n)
      grid_singleton (grid_extends (K^2) n) (shortLinks (K^2) n (by positivity))
      (grid_detect n (by positivity)) (gridLinks n) (grid_all n) grid_row (h_separate hs)
      List.mem_finRange h₀ h₁ (grid_gap hn hk g.hnk hc hd hC g.hu (by linarith [h.hd])) ha hb⟩
  · intro F hF
    rw [hMean,free_total]
    exact t.endpoint F hF
  · intro F _
    exact (total_ceiling (freeWeight (triples n) F) hp.le (by linarith [g.hu])).trans
      (he.le.trans g.width)
  · intro F hF
    rw [hMean,free_total]
    exact t.src F hF
  · intro F hF
    rw [hMean,free_total]
    exact t.tgt F hF

def correctedPrice (S k : ℕ) (R A δ : ℝ) :=
  max (4098*δ) (2*(S*unitLoss S k A δ) + 2*R*A + 4*δ^2)

theorem grid_corrected (hc : 0 < c) (hd : c ≤ d) (hC : d ≤ C)
    (h : Budget K c C A δ X Y) (g : Global n K B k c C d δ X)
    (hs : U.Pairwise Disjoint) (hlen : U.length ≤ S)
    (hR : 0 < R) (hψ : OffsetLip R ψ) (readout : ℤ → ℕ) :
    JointBound (triples n) (adjusted (triples n) M U ψ readout) (d/n) ⌊d*n⌋₊ U
      (correctedPrice S k R A δ) := by
  have hm : 1 ≤ ⌊d*n⌋₊ := Nat.le_floor (by push_cast; linarith [g.size])
  have hj := Nat.sub_add_cancel hm
  have he : hMean (triples n) univ (d/n) = allMean n (d/n) := by rw [hMean,free_total]; rfl
  rcases le_total δ (allMean n (d/n)) with ht|ht
  · obtain ⟨x,y,z,D,T⟩ := grid_family hc hd hC h g hj ht
    have hμ : 0 < hMean (triples n) univ (d/n) := he.symm ▸ h.pos.trans_le ht
    have hb := corrected_bound D T hμ hs hR hψ
      (E := S*unitLoss S k A δ) (fun _ hf => moves_joint D T hs hlen hf) readout
    rw [hj] at hb
    exact fun _ hf => (hb _ hf).trans (le_max_right ..)
  have hp : 0 < d/n := by have := g.hn; have := hc.trans_le hd; positivity
  have hcen := (exact_levels hp.le g.hu
    (show 16384 ≤ center (Point n) (d/n) by rw [center_exact g.hn]; exact g.size)
    (show ⌊d*n⌋₊-1+1 = ⌊center (Point n) (d/n)⌋₊ by rwa [center_exact g.hn])).2
  rw [hj] at hcen
  have hu := (below_whole (triples n) (footprint U) hp.le (by linarith [g.hu])).trans (he.le.trans ht)
  exact fun _ hf => (sparse_joint (triples n) _ hcen hs _ hf).trans
    (le_max_of_le_left (mul_le_mul_of_nonneg_left hu (by norm_num)))

theorem grid_remaining (n : ℕ) : remaining (triples n) M = Square.residual := by
  funext s
  have h := optimum_sum s
  rw [number,univ_inter] at h
  unfold remaining
  omega

end
end Conditioning.Bridges
