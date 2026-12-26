import DirectTotal
import UniformIsolation

/-! Conditional product approximation for growing lists with bounded total mean. -/
namespace Conditioning.Bridges
open Filter Topology Finset Real Decouple Stein Slices
noncomputable section
open scoped Classical
variable {α : Type*} [DecidableEq α] [Fintype α] {m B k S : ℕ}
variable {p a b c δ A : ℝ}
variable {H : Finset (Finset α)} {r : Finset α → ℕ} {w : Score α}
variable {U : List (Finset α)} {F : Finset α} {f : ℕ → List ℕ → ℝ}

variable {C e D W v L : ℝ}

def criticalRate (L D δ v : ℝ) (S : ℕ) :=
  9*rankScale D*√L + 36*δ^2*L + 9*(v*√(S:ℝ))*√L

structure CriticalLoad (H : Finset (Finset α)) (r : Finset α → ℕ) (w : Score α)
    (m B k : ℕ) (p W D C e v L : ℝ) : Prop extends
    NormalizedLoad H r w m B k p W D C e where
  rankOf : RankOf H r
  legal : ∀ x, Legal H {x}
  extension : ExtendsFree H w
  bound : hMean H univ p ≤ L
  tolerance : 0 < v
  small : v ≤ 1
  rounding : 1+4098*p*center α p ≤ v/2*√(center α p)
  variance : ∀ F, (freeWeight H F).spread p ≤ hMean H F p * (v/4096)^2

theorem critical_joint (h : CriticalLoad H r w m B k p W D C e v L)
    (hd : loadScale C e ≤ 1) (hD : 100000^2 ≤ D)
    (hs : U.Pairwise Disjoint) (hlen : U.length ≤ S) (hf : ∀ i t, |f i t| ≤ 1) :
    |hGap H r p (m+1) U f| ≤ criticalRate L D (loadScale C e) v S := by
  refine (direct_load_joint h.toNormalizedLoad hd hD h.rankOf h.legal h.extension
    h.tolerance h.small h.rounding h.variance hs hlen hf).trans ?_
  have := h.tolerance
  have hb := h.bound
  unfold criticalRate rankScale
  gcongr

theorem critical_conditional (h : CriticalLoad H r w m B k p W D C e v L)
    (hd : loadScale C e ≤ 1) (hD : 100000^2 ≤ D)
    (hs : U.Pairwise Disjoint) (hlen : U.length ≤ S) :
    hDistance H r p (m+1) U ≤ criticalRate L D (loadScale C e) v S := by
  unfold hDistance
  apply slice_conditional (Q := hProduct H p U)
  exact fun _ hf => critical_joint h hd hD hs hlen hf

theorem critical_residue {q : ℕ} (h : CriticalLoad H r w m B k p W D C e v L)
    (hd : loadScale C e ≤ 1) (hD : 100000^2 ≤ D) (hq : 0 < q)
    (hs : U.Pairwise Disjoint) (hlen : U.length ≤ S) (hf : ∀ i t, |f i t| ≤ 1) :
    residueError H r p (m+1) q U f ≤ criticalRate L D (loadScale C e) v S +
      (100000*((q:ℝ)/√(D*hMean H univ p)) + 4*loadScale C e^2) := by
  obtain ⟨P,E⟩ := load_family (normalized_test h.toNormalizedLoad hd hD) h.rankOf h.legal h.extension
  have hh := critical_joint h hd hD hs hlen (f := fun i t => f (i%q) t) (fun _ _ => hf _ _)
  have hv := rank_uniform_mod P E.ha hq (g := fun j => hProduct H p U (f j))
    (fun j => product_unit H U E.hp.le (by linarith [P.upper]) (hf j))
  unfold residueError
  refine (abs_sub_le _ _ _).trans (add_le_add hh (hv.trans (add_le_add ?_ le_rfl)))
  obtain ⟨J⟩ := P.family [] (by simp)
  have hn : (univ : Finset α).Nonempty := card_pos.mp (by
    rw [card_univ]
    exact (Nat.succ_pos m).trans_le J.finish.valid)
  have hb := (le_div_iff₀' (Real.sqrt_pos.mpr h.mass)).mpr (E.endpoint univ hn)
  refine (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg q)).trans_eq ?_
  rw [Real.sqrt_mul (by linarith : 0 ≤ D)]
  unfold rankScale
  ring

section
variable {S k m B q : ℕ → ℕ} {C e D p v : ℕ → ℝ}
variable {V : ℕ → Type*} [∀ n, DecidableEq (V n)] [∀ n, Fintype (V n)]
variable {H : ∀ n, Finset (Finset (V n))} {r : ∀ n, Finset (V n) → ℕ}
variable {w : ∀ n, Score (V n)}

structure CriticalGrowth (S : ℕ → ℕ) (C e D v : ℕ → ℝ) : Prop where
  gain : Tendsto D atTop atTop
  scale : Tendsto (fun n => loadScale (C n) (e n)) atTop (𝓝 0)
  regional : Tendsto (fun n => v n * √(S n:ℝ)) atTop (𝓝 0)

theorem critical_zero (g : CriticalGrowth S C e D v) (L : ℝ) :
    Tendsto (fun n => criticalRate L (D n) (loadScale (C n) (e n)) (v n) (S n))
      atTop (𝓝 0) := by
  have hy : Tendsto (fun n => √(D n)) atTop atTop := by
    refine tendsto_atTop.2 fun x => ?_
    filter_upwards [g.gain.eventually_ge_atTop (x^2)] with n hn
    exact (le_abs_self x).trans ((Real.sqrt_sq_eq_abs x).symm.le.trans (Real.sqrt_le_sqrt hn))
  have ha := (tendsto_const_nhds (x := (100000:ℝ))).div_atTop
    hy
  have hd := (((ha.const_mul 9).mul_const (√L)).add
    (((g.scale.pow 2).const_mul 36).mul_const L)).add ((g.regional.const_mul 9).mul_const (√L))
  simpa only [Function.comp_def,criticalRate,rankScale,zero_pow (by decide : 2 ≠ 0),
    mul_zero,zero_mul,add_zero] using hd

theorem critical_lists (g : CriticalGrowth S C e D v)
    (hc : ∀ᶠ n in atTop, Central (V n) (p n) (m n+1))
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, η ≤ hMean (H n) univ (p n) →
      ∃ W : ℝ, CriticalLoad (H n) (r n) (w n) (m n) (B n) (k n) (p n) W
        (D n) (C n) (e n) (v n) L)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ U : List (Finset (V n)), U.Pairwise Disjoint → U.length ≤ S n →
      hDistance (H n) (r n) (p n) (m n+1) U < ε := by
  filter_upwards [hc,h (ε/4098) (by positivity),g.gain.eventually_ge_atTop (100000^2),
    g.scale.eventually_lt_const zero_lt_one,(critical_zero g L).eventually_lt_const hε]
    with n hcen ht hD he hsmall U hs hlen
  by_cases hh : ε/4098 ≤ hMean (H n) univ (p n)
  · obtain ⟨W,hW⟩ := ht hh
    exact (critical_conditional hW he.le hD hs hlen).trans_lt hsmall
  · have hu := below_whole (H n) (footprint U) hcen.hp (by linarith [hcen.hu])
    exact (sparse_label (H n) (r n) hcen hs).trans_lt (by linarith only [hu,hh])

theorem critical_residues (g : CriticalGrowth S C e D v)
    (hq : ∀ᶠ n in atTop, 0 < q n)
    (hq' : Tendsto (fun n => (q n:ℝ)/√(D n*hMean (H n) univ (p n))) atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, ∃ W : ℝ, CriticalLoad (H n) (r n) (w n) (m n) (B n) (k n)
      (p n) W (D n) (C n) (e n) (v n) L)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ U : List (Finset (V n)), U.Pairwise Disjoint → U.length ≤ S n →
      ∀ f : ℕ → List ℕ → ℝ, (∀ i t, |f i t| ≤ 1) →
      residueError (H n) (r n) (p n) (m n+1) (q n) U f < ε := by
  have ht := (critical_zero g L).add ((hq'.const_mul 100000).add ((g.scale.pow 2).const_mul 4))
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at ht
  filter_upwards [hq,h,g.gain.eventually_ge_atTop (100000^2),
    g.scale.eventually_lt_const zero_lt_one,ht.eventually_lt_const hε]
    with n hq0 h0 hD he hsmall U hs hlen f hf
  obtain ⟨W,hW⟩ := h0
  exact (critical_residue hW he.le hD hq0 hs hlen hf).trans_lt hsmall

end

end
end Conditioning.Bridges
