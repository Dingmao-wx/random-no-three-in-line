import RankResidues

/-! Pool disjoint regional means before estimating the cost of a rank translation. -/
namespace Conditioning.Bridges
open Filter Topology Finset Real Decouple Stein Slices
noncomputable section
open scoped Classical
variable {α : Type*} [DecidableEq α] [Fintype α] {m B k S : ℕ}
variable {p a b c δ A : ℝ}
variable {H : Finset (Finset α)} {r : Finset α → ℕ} {w : Score α}
variable {U : List (Finset α)} {F : Finset α} {f : ℕ → List ℕ → ℝ}

def footprint (U : List (Finset α)) := U.toFinset.biUnion id

theorem hMean_cons (hs : (F::U).Pairwise Disjoint) :
    hMean H (footprint (F::U)) p = hMean H F p + hMean H (footprint U) p := by
  have hd : Disjoint F (footprint U) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨G,hG,hxG⟩ := mem_biUnion.mp hy
    exact disjoint_left.mp ((List.pairwise_cons.mp hs).1 _ (List.mem_toFinset.mp hG)) hx hxG
  have he : footprint (F::U) = F ∪ footprint U := by simp [footprint]
  simp only [he,hMean,← Score.incoming_mean,avg,← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [← mul_add,free_in,free_in,free_in,number,number,number,union_inter_distrib_right,
    card_union_of_disjoint (hd.mono inter_subset_left inter_subset_left),Nat.cast_add]

theorem root_step {n x y : ℝ} (hn : 0 ≤ n) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    √x + √n * √y ≤ √(n+1) * √(x+y) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [add_sq,mul_pow,mul_pow,Real.sq_sqrt hx,Real.sq_sqrt hn,Real.sq_sqrt hy,
    Real.sq_sqrt (by positivity : 0 ≤ n+1),Real.sq_sqrt (by positivity : 0 ≤ x+y)]
  have hh := sq_nonneg (√n*√x - √y)
  rw [sub_sq,mul_pow,Real.sq_sqrt hn,Real.sq_sqrt hx,Real.sq_sqrt hy] at hh
  linarith only [hh]

def localCost (S k : ℕ) (δ : ℝ) := channelLoss S k 1 0 δ

theorem localCost_nn (hδ : 0 ≤ δ) : 0 ≤ localCost S k δ := by
  have := factor_nn S k
  unfold localCost channelLoss
  positivity

def pooledCost (S k : ℕ) (δ A : ℝ) := S * localCost S k δ + 6 * √(S:ℝ) * A

variable (D : ListMoves H r m p a b c)
variable (E : ChannelBounds H m B k p a b c A δ)
include D E

theorem pooled_sorted (hs : U.Pairwise Disjoint) (hn : ∀ T ∈ U, T.Nonempty)
    (hl : U.length ≤ S) (ho : hOrdered H p U) (hf : ∀ i t, |f i t| ≤ 1) :
    |hGap H r p (m+1) U f| ≤ U.length * localCost S k δ +
      6*a*(√(U.length:ℝ) * √(hMean H (footprint U) p)) := by
  induction U generalizing f with
  | nil => simp [hGap,hCounts,hProduct]
  | cons F U ih =>
    let g := fun i t => Stein.mean (hMean H F p) (fun j => f i (j::t))
    have hp := h_positive H D.legal E.hp D.upper (hn F (by simp))
    have hg : ∀ i t, |g i t| ≤ 1 := fun _ _ => mean_le hp (fun _ => hf _ _)
    have hh := moves_head_local D E hs hn hl ho hf
    have ht := ih (List.pairwise_cons.mp hs).2 (fun T hT => hn T (List.mem_cons_of_mem F hT))
      ((show U.length ≤ (F::U).length by simp).trans hl) (List.pairwise_cons.mp ho).2 hg
    have hy : 0 ≤ hMean H (footprint U) p :=
      total_pos _ E.hp.le (by linarith [D.upper])
    have hroot := mul_le_mul_of_nonneg_left (root_step (Nat.cast_nonneg U.length) hp.le hy)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 6) E.ha)
    rw [hGap,List.length_cons,Nat.cast_add,Nat.cast_one,hMean_cons hs]
    refine (abs_sub_le _ (slice univ (m+1) (fun s => g (r s) (hCounts H U s))) _).trans
      ((add_le_add hh ht).trans ?_)
    unfold localCost channelLoss
    linarith only [hroot]

theorem pooled_joint (hs : U.Pairwise Disjoint) (hl : U.length ≤ S)
    (hf : ∀ i t, |f i t| ≤ 1) :
    |hGap H r p (m+1) U f| ≤ pooledCost S k δ A := by
  apply sorted_bound D E hs hl hf
  intro V g hsv hnv hv ho hu
  refine (pooled_sorted D E hsv hnv hv ho hu).trans (add_le_add
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hv) (localCost_nn E.positive.le)) ?_)
  have h : √(hMean H (footprint V) p)*a ≤ A := by
    obtain ⟨P⟩ := D.family [] (by simp)
    have hn : (univ : Finset α).Nonempty := card_pos.mp (by
      rw [card_univ]
      exact (Nat.succ_pos m).trans_le P.finish.valid)
    exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt
      (below_whole H _ E.hp.le (by linarith [D.upper]))) E.ha).trans (E.endpoint _ hn)
  calc
    _ = 6 * √(V.length:ℝ) * (√(hMean H (footprint V) p)*a) := by ring
    _ ≤ 6 * √(V.length:ℝ) * A := by gcongr
    _ ≤ 6 * √(S:ℝ) * A := by have := E.amp; gcongr

theorem pooled_conditional (hs : U.Pairwise Disjoint) (hl : U.length ≤ S) :
    hDistance H r p (m+1) U ≤ pooledCost S k δ A := by
  unfold hDistance
  apply slice_conditional (Q := hProduct H p U)
  exact fun _ hf => pooled_joint D E hs hl hf

end
end Conditioning.Bridges
