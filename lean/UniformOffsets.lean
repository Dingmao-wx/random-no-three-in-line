import CorrectedRank

/-! The Lipschitz constant may vary. In the two moment regimes it suffices
that the constant divided by the square root of the gain tends to zero. -/
namespace Conditioning.Bridges
open Filter Topology Finset Real Decouple Stein Slices
noncomputable section
open scoped Classical

variable {S k m B : ℕ → ℕ} {K C e D p v : ℕ → ℝ} {L : ℝ}
variable {V : ℕ → Type*} [∀ n, DecidableEq (V n)] [∀ n, Fintype (V n)]
variable {H : ∀ n, Finset (Finset (V n))} {r : ∀ n, Finset (V n) → ℕ}
variable {w : ∀ n, Score (V n)}

def OffsetLimit (H : ∀ n, Finset (Finset (V n))) (r : ∀ n, Finset (V n) → ℕ)
    (p : ℕ → ℝ) (m S : ℕ → ℕ) (K : ℕ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ U : List (Finset (V n)), U.Pairwise Disjoint →
    U.length ≤ S n → ∀ ψ : List ℕ → ℤ, OffsetLip (K n) ψ → ∀ readout : ℤ → ℕ,
    ∃ E < ε, JointBound (H n) (adjusted (H n) (r n) U ψ readout) (p n) (m n+1) U E

theorem gain_root (hd : Tendsto D atTop atTop) :
    Tendsto (fun n => √(D n)) atTop atTop := by
  refine tendsto_atTop.2 fun x => ?_
  filter_upwards [hd.eventually_ge_atTop (x^2)] with n hn
  exact (le_abs_self x).trans ((Real.sqrt_sq_eq_abs x).symm.le.trans (Real.sqrt_le_sqrt hn))

theorem offset_zero (h : Tendsto (fun n => K n/√(D n)) atTop (𝓝 0)) :
    Tendsto (fun n => 2*K n*rankScale (D n)) atTop (𝓝 0) := by
  have ht := h.const_mul 200000
  rw [mul_zero] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  unfold rankScale
  ring

theorem offset_distance (h : OffsetLimit H r p m S K) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ U : List (Finset (V n)), U.Pairwise Disjoint →
      U.length ≤ S n → ∀ ψ : List ℕ → ℤ, OffsetLip (K n) ψ → ∀ readout : ℤ → ℕ,
      hDistance (H n) (adjusted (H n) (r n) U ψ readout) (p n) (m n+1) U < ε := by
  filter_upwards [h ε he] with n hn U hs hl ψ hψ f
  obtain ⟨_,he',h'⟩ := hn U hs hl ψ hψ f
  exact (joint_distance h').trans_lt he'

theorem offset_remaining (h : OffsetLimit H r p m (fun n => S n+1) (fun _ => 1))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ U : List (Finset (V n)), U.Pairwise Disjoint →
      U.length ≤ S n → hDistance (H n) (remaining (H n) (r n)) (p n) (m n+1) U < ε := by
  filter_upwards [h ε he] with n hn U hs hl
  have hlen : (completeRegions U).length ≤ S n+1 := by simpa [completeRegions] using hl
  obtain ⟨_,he',h'⟩ := hn _ (complete_disjoint hs) hlen _ total_lip Int.toNat
  exact (remaining_bound hs h').trans_lt he'

theorem rare_offset {α : Type*} [DecidableEq α] [Fintype α] {p ε : ℝ} {m : ℕ}
    (H : Finset (Finset α)) (r : Finset α → ℕ) (hc : Central α p m)
    (ha : ¬ ε/4098 ≤ hMean H univ p) {U : List (Finset α)} (hs : U.Pairwise Disjoint) :
    ∃ E < ε, JointBound H r p m U E := by
  have hu := below_whole H (footprint U) hc.hp (by linarith [hc.hu])
  exact ⟨4098*hMean H (footprint U) p,by linarith only [hu,ha],sparse_joint H r hc hs⟩

theorem uniform_offsets (g : ListGrowth S k C e D)
    (hK : ∀ᶠ n in atTop, 0 < K n) (hsmall : Tendsto (fun n => K n/√(D n)) atTop (𝓝 0))
    (hc : ∀ᶠ n in atTop, Central (V n) (p n) (m n+1))
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, η ≤ hMean (H n) univ (p n) →
      RankOf (H n) (r n) ∧ (∀ x, Legal (H n) {x}) ∧ ExtendsFree (H n) (w n) ∧
      ∃ W : ℝ, NormalizedLoad (H n) (r n) (w n) (m n) (B n) (k n) (p n) W (D n) (C n) (e n)) :
    OffsetLimit H r p m S K := by
  intro ε hε
  have ht := (((rate_zero g).const_mul 2).add (offset_zero hsmall)).add (g.moments.const_mul 16384)
  simp only [mul_zero,add_zero] at ht
  filter_upwards [hc,h (ε/4098) (by positivity),g.depth,g.gain.eventually_ge_atTop (100000^2),
    g.moments.eventually_lt_const (by norm_num : (0:ℝ) < 1/4096),
    ht.eventually_lt_const hε,hK] with n hcen hh hk hD he hlim hpos U hs hlen ψ hψ f
  by_cases ha : ε/4098 ≤ hMean (H n) univ (p n)
  · obtain ⟨hr,hl,hw,W,hW⟩ := hh ha
    have hd := scale_le_list (S := S n) (k n) hW.constant hW.pos
    have hδ : loadScale (C n) (e n) ≤ 1 := by linarith only [he,hd]
    have hδ' : 0 < loadScale (C n) (e n) := (normalized_test hW hδ hD).pos
    have hv := normalized_corrected hW hk hδ hD hr hl hw hs hlen hpos hψ f
    refine ⟨_,?_,hv⟩
    have hb : loadScale (C n) (e n)^2 ≤ loadScale (C n) (e n) := by nlinarith
    linarith only [hb,hd,hlim]
  exact rare_offset _ _ hcen ha hs

theorem critical_offsets (g : CriticalGrowth S C e D v)
    (hK : ∀ᶠ n in atTop, 0 < K n) (hsmall : Tendsto (fun n => K n/√(D n)) atTop (𝓝 0))
    (hc : ∀ᶠ n in atTop, Central (V n) (p n) (m n+1))
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, η ≤ hMean (H n) univ (p n) →
      ∃ W : ℝ, CriticalLoad (H n) (r n) (w n) (m n) (B n) (k n) (p n) W
        (D n) (C n) (e n) (v n) L) :
    OffsetLimit H r p m S K := by
  intro ε hε
  have ht := (((critical_zero g L).const_mul 2).add (offset_zero hsmall)).add
    ((g.scale.pow 2).const_mul 4)
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at ht
  filter_upwards [hc,h (ε/4098) (by positivity),g.gain.eventually_ge_atTop (100000^2),
    g.scale.eventually_lt_const zero_lt_one,ht.eventually_lt_const hε,hK]
    with n hcen hh hD he hlim hpos U hs hlen ψ hψ f
  by_cases ha : ε/4098 ≤ hMean (H n) univ (p n)
  · obtain ⟨W,hW⟩ := hh ha
    exact ⟨_,hlim,critical_corrected hW he.le hD hs hlen hpos hψ f⟩
  exact rare_offset _ _ hcen ha hs

theorem uniform_remaining (g : ListGrowth (fun n => S n+1) k C e D)
    (hc : ∀ᶠ n in atTop, Central (V n) (p n) (m n+1))
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, η ≤ hMean (H n) univ (p n) →
      RankOf (H n) (r n) ∧ (∀ x, Legal (H n) {x}) ∧ ExtendsFree (H n) (w n) ∧
      ∃ W : ℝ, NormalizedLoad (H n) (r n) (w n) (m n) (B n) (k n) (p n) W (D n) (C n) (e n))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ U : List (Finset (V n)), U.Pairwise Disjoint →
      U.length ≤ S n → hDistance (H n) (remaining (H n) (r n)) (p n) (m n+1) U < ε :=
  offset_remaining (uniform_offsets g (K := fun _ => 1) (Eventually.of_forall fun _ => zero_lt_one)
    (tendsto_const_nhds.div_atTop (gain_root g.gain)) hc h) he

theorem critical_remaining (g : CriticalGrowth (fun n => S n+1) C e D v)
    (hc : ∀ᶠ n in atTop, Central (V n) (p n) (m n+1))
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, η ≤ hMean (H n) univ (p n) →
      ∃ W : ℝ, CriticalLoad (H n) (r n) (w n) (m n) (B n) (k n) (p n) W
        (D n) (C n) (e n) (v n) L)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ U : List (Finset (V n)), U.Pairwise Disjoint →
      U.length ≤ S n → hDistance (H n) (remaining (H n) (r n)) (p n) (m n+1) U < ε :=
  offset_remaining (critical_offsets g (K := fun _ => 1) (Eventually.of_forall fun _ => zero_lt_one)
    (tendsto_const_nhds.div_atTop (gain_root g.gain)) hc h) he

end
end Conditioning.Bridges
