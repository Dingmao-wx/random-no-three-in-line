import PooledRate
import SparseLabel

/-! Uniform conditional laws on sequences of finite hypergraphs.
The moment bounds may be restricted to indices with mean bounded below. -/
namespace Conditioning.Bridges
open Filter Topology Finset Real Decouple Stein Slices
noncomputable section
open scoped Classical
variable {S k m B q : ℕ → ℕ} {C e D p : ℕ → ℝ}

structure ListGrowth (S k : ℕ → ℕ) (C e D : ℕ → ℝ) : Prop where
  depth : ∀ᶠ n in atTop, 0 < k n
  gain : Tendsto D atTop atTop
  width : Tendsto (fun n => (S n:ℝ)/D n) atTop (𝓝 0)
  moments : Tendsto (fun n => listTerm (S n) (k n) (C n) (e n)) atTop (𝓝 0)

theorem rate_zero (g : ListGrowth S k C e D) :
    Tendsto (fun n => pooledRate (S n) (k n) (C n) (e n) (D n)) atTop (𝓝 0) := by
  simpa only [pooledRate,Real.sqrt_zero,mul_zero,add_zero] using
    (g.moments.const_mul 204800000).add (g.width.sqrt.const_mul 600000)

variable {V : ℕ → Type*} [∀ n, DecidableEq (V n)] [∀ n, Fintype (V n)]
variable {H : ∀ n, Finset (Finset (V n))} {r : ∀ n, Finset (V n) → ℕ}
variable {w : ∀ n, Score (V n)}

theorem uniform_isolation (g : ListGrowth S k C e D)
    (hc : ∀ᶠ n in atTop, Central (V n) (p n) (m n+1))
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, η ≤ hMean (H n) univ (p n) →
      RankOf (H n) (r n) ∧ (∀ x, Legal (H n) {x}) ∧ ExtendsFree (H n) (w n) ∧
      ∃ W : ℝ, NormalizedLoad (H n) (r n) (w n) (m n) (B n) (k n) (p n) W (D n) (C n) (e n))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ U : List (Finset (V n)), U.Pairwise Disjoint → U.length ≤ S n →
      hDistance (H n) (r n) (p n) (m n+1) U < ε := by
  filter_upwards [hc,h (ε/4098) (by positivity),g.depth,g.gain.eventually_ge_atTop (100000^2),
    g.moments.eventually_lt_const (by norm_num : (0:ℝ) < 1/4096),
    (rate_zero g).eventually_lt_const hε] with n hcen ht hk hD he hsmall U hs hlen
  by_cases hh : ε/4098 ≤ hMean (H n) univ (p n)
  · obtain ⟨hr,hl,hw,W,hW⟩ := ht hh
    have hd := scale_le_list (S := S n) (k n) hW.constant hW.pos
    exact (normalized_conditional hW hk (by linarith only [he,hd]) hD hr hl hw hs hlen).trans_lt hsmall
  · have hu := below_whole (H n) (footprint U) hcen.hp (by linarith [hcen.hu])
    exact (sparse_label (H n) (r n) hcen hs).trans_lt (by linarith only [hu,hh])

theorem uniform_residues (g : ListGrowth S k C e D)
    (hq : ∀ᶠ n in atTop, 0 < q n)
    (hq' : Tendsto (fun n => (q n:ℝ)/√(D n*hMean (H n) univ (p n))) atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, RankOf (H n) (r n) ∧ (∀ x, Legal (H n) {x}) ∧
      ExtendsFree (H n) (w n) ∧
      ∃ W : ℝ, NormalizedLoad (H n) (r n) (w n) (m n) (B n) (k n) (p n) W (D n) (C n) (e n))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ U : List (Finset (V n)), U.Pairwise Disjoint → U.length ≤ S n →
      ∀ f : ℕ → List ℕ → ℝ, (∀ i t, |f i t| ≤ 1) →
      residueError (H n) (r n) (p n) (m n+1) (q n) U f < ε := by
  have ht := (rate_zero g).add ((hq'.const_mul 100000).add (g.moments.const_mul 16384))
  simp only [mul_zero,add_zero] at ht
  filter_upwards [hq,h,g.depth,g.gain.eventually_ge_atTop (100000^2),
    g.moments.eventually_lt_const (by norm_num : (0:ℝ) < 1/4096),
    ht.eventually_lt_const hε] with n hq0 h0 hk hD he hsmall U hs hlen f hf
  obtain ⟨hr,hl,hw,W,hW⟩ := h0
  have hd := scale_le_list (S := S n) (k n) hW.constant hW.pos
  exact (normalized_residue hW hk (by linarith only [he,hd]) hD hr hl hw hq0 hs hlen hf).trans_lt hsmall

end
end Conditioning.Bridges
