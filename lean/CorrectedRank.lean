import LabelShift

/-! Complete a disjoint family by its complement, then drop the auxiliary
coordinate after changing the label. -/
namespace Conditioning.Bridges
open Filter Topology Finset Real Decouple Stein Slices
noncomputable section
open scoped Classical
variable {α : Type*} [DecidableEq α] [Fintype α] {m B k S : ℕ}
variable {p a b c δ A : ℝ}
variable {H : Finset (Finset α)} {r : Finset α → ℕ} {w : Score α}
variable {U : List (Finset α)} {F : Finset α} {f : ℕ → List ℕ → ℝ}

variable {K E : ℝ} {ψ : List ℕ → ℤ} {readout : ℤ → ℕ}

def completeRegions (U : List (Finset α)) := (univ \ footprint U)::U

def negativeTotal (v : List ℕ) : ℤ := -(v.sum:ℤ)

def remaining (H : Finset (Finset α)) (r : Finset α → ℕ) (s : Finset α) :=
  r s - (iso H s).card

theorem total_lip : OffsetLip 1 negativeTotal := by
  intro u t i j
  simp only [negativeTotal,List.sum_append,List.sum_cons,Int.cast_neg,Int.cast_natCast,
    Nat.cast_add,Int.cast_add,one_mul]
  push_cast
  rw [abs_sub_comm (i:ℝ)]
  exact le_of_eq (congrArg abs (by ring))

theorem complete_disjoint (hs : U.Pairwise Disjoint) :
    (completeRegions U).Pairwise Disjoint := by
  refine List.pairwise_cons.mpr ⟨?_,hs⟩
  intro F hF
  exact Disjoint.mono_right (show F ⊆ footprint U from fun x hx =>
    mem_biUnion.mpr ⟨F,List.mem_toFinset.mpr hF,hx⟩) disjoint_sdiff.symm

omit [Fintype α] in
theorem hCounts_sum (hs : U.Pairwise Disjoint) (s : Finset α) :
    (hCounts H U s).sum = number H (footprint U) s := by
  induction U with
  | nil => simp [hCounts,footprint,number]
  | cons F U ih =>
    obtain ⟨hf,ht⟩ := List.pairwise_cons.mp hs
    have h : Disjoint F (footprint U) := by
      refine disjoint_left.mpr fun x hx hy => ?_
      obtain ⟨G,hG,hxG⟩ := mem_biUnion.mp hy
      exact disjoint_left.mp (hf _ (List.mem_toFinset.mp hG)) hx hxG
    have he : footprint (F::U) = F ∪ footprint U := by simp [footprint]
    change number H F s + (hCounts H U s).sum = _
    rw [ih ht,he,number,number,number,union_inter_distrib_right,
      card_union_of_disjoint (h.mono inter_subset_left inter_subset_left)]

theorem remaining_eq (H : Finset (Finset α)) (r : Finset α → ℕ) (hs : U.Pairwise Disjoint) :
    adjusted H r (completeRegions U) negativeTotal Int.toNat = remaining H r := by
  have he : footprint (completeRegions U) = univ := by
    have hh : footprint (completeRegions U) = (univ \ footprint U) ∪ footprint U := by
      simp [completeRegions,footprint]
    rw [hh,sdiff_union_of_subset (subset_univ _)]
  funext s
  rw [adjusted,negativeTotal,hCounts_sum (complete_disjoint hs),he,number,univ_inter,remaining]
  omega

theorem drop_head (h : JointBound H r p m (F::U) E) :
    JointBound H r p m U E := by
  intro g hg
  have ht := h (fun i t => g i t.tail) (fun _ _ => hg _ _)
  simpa only [hGap,hProduct,hCounts,List.map_cons,List.tail_cons,mean_constant] using ht

theorem remaining_bound (hs : U.Pairwise Disjoint)
    (h : JointBound H (adjusted H r (completeRegions U) negativeTotal Int.toNat)
      p m (completeRegions U) E) : hDistance H (remaining H r) p m U ≤ E := by
  rw [remaining_eq H r hs] at h
  exact joint_distance (drop_head h)

theorem pooled_corrected (D : ListMoves H r m p a b c)
    (T : ChannelBounds H m B k p a b c A δ) (hm : 0 < hMean H univ p)
    (hs : U.Pairwise Disjoint) (hlen : U.length ≤ S)
    (hK : 0 < K) (hψ : OffsetLip K ψ) (readout : ℤ → ℕ) :
    JointBound H (adjusted H r U ψ readout) p (m+1) U
      (2*pooledCost S k δ A + 2*K*A + 4*δ^2) :=
  corrected_bound D T hm hs hK hψ (fun _ hf => pooled_joint D T hs hlen hf) readout

variable {C e D v L W : ℝ}

theorem normalized_corrected (h : NormalizedLoad H r w m B k p W D C e)
    (hk : 0 < k) (hd : loadScale C e ≤ 1) (hD : 100000^2 ≤ D)
    (hr : RankOf H r) (hl : ∀ x, Legal H {x}) (hw : ExtendsFree H w)
    (hs : U.Pairwise Disjoint) (hlen : U.length ≤ S)
    (hK : 0 < K) (hψ : OffsetLip K ψ) (readout : ℤ → ℕ) :
    JointBound H (adjusted H r U ψ readout) p (m+1) U
      (2*pooledRate S k C e D + 2*K*rankScale D + 4*loadScale C e^2) := by
  obtain ⟨P,T⟩ := load_family (normalized_test h hd hD) hr hl hw
  exact corrected_bound P T h.mass hs hK hψ
    (fun _ hf => (pooled_joint P T hs hlen hf).trans (pooled_rate hk h.constant h.pos)) readout

theorem critical_corrected (h : CriticalLoad H r w m B k p W D C e v L)
    (hd : loadScale C e ≤ 1) (hD : 100000^2 ≤ D)
    (hs : U.Pairwise Disjoint) (hlen : U.length ≤ S)
    (hK : 0 < K) (hψ : OffsetLip K ψ) (readout : ℤ → ℕ) :
    JointBound H (adjusted H r U ψ readout) p (m+1) U
      (2*criticalRate L D (loadScale C e) v S + 2*K*rankScale D + 4*loadScale C e^2) := by
  obtain ⟨P,T⟩ := load_family (normalized_test h.toNormalizedLoad hd hD) h.rankOf h.legal h.extension
  exact corrected_bound P T h.mass hs hK hψ
    (fun _ hf => critical_joint h hd hD hs hlen hf) readout

end
end Conditioning.Bridges
