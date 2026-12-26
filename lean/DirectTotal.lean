import ConstantStein
import NormalizedLoad

/-! Low total mean. Only the regional source error pays a list-length factor. -/
namespace Conditioning.Bridges
open Filter Topology Finset Real Decouple Stein Slices
noncomputable section
open scoped Classical
variable {α : Type*} [DecidableEq α] [Fintype α] {m B k S : ℕ}
variable {p a b c δ A : ℝ}
variable {H : Finset (Finset α)} {r : Finset α → ℕ} {w : Score α}
variable {U : List (Finset α)} {F : Finset α} {f : ℕ → List ℕ → ℝ}

variable {v : ℝ}
variable (D : ListMoves H r m p a b c)
variable (E : ChannelBounds H m B k p a b c A δ)
variable (hv : 0 ≤ v) (hsr : ∀ F : Finset α, F.Nonempty →
  sourceCost (freeWeight H F) m p ≤ v * √(hMean H F p))
include D E hv hsr


theorem direct_sorted (hs : U.Pairwise Disjoint) (hn : ∀ T ∈ U, T.Nonempty)
    (hf : ∀ i t, |f i t| ≤ 1) :
    |hGap H r p (m+1) U f| ≤ (9*a+18*(b+c))*hMean H (footprint U) p +
      9*v*(√(U.length:ℝ) * √(hMean H (footprint U) p)) := by
  induction U generalizing f with
  | nil =>
    have he : hMean H (footprint []) p = 0 := by
      rw [hMean,← Score.incoming_mean,← avg_const p 0 (univ : Finset α)]
      exact avg_congr p fun s _ => by simp [free_in,number,footprint]
    simp [hGap,hCounts,hProduct,he]
  | cons F U ih =>
    let g := fun i t => Stein.mean (hMean H F p) (fun j => f i (j::t))
    have hp := h_positive H D.legal E.hp D.upper (hn F (by simp))
    have hg : ∀ i t, |g i t| ≤ 1 := fun _ _ => mean_le hp (fun _ => hf _ _)
    have hh := constant_head D E hv hsr hs (hn F (by simp)) hf
    have ht := ih (List.pairwise_cons.mp hs).2 (fun T hT => hn T (List.mem_cons_of_mem F hT))
      hg
    have hy : 0 ≤ hMean H (footprint U) p :=
      total_pos _ E.hp.le (by linarith [D.upper])
    have hroot := mul_le_mul_of_nonneg_left (root_step (Nat.cast_nonneg U.length) hp.le hy)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 9) hv)
    rw [hGap,List.length_cons,Nat.cast_add,Nat.cast_one,hMean_cons hs]
    refine (abs_sub_le _ (slice univ (m+1) (fun s => g (r s) (hCounts H U s))) _).trans
      ((add_le_add hh ht).trans ?_)
    linarith only [hroot]


theorem direct_joint (hs : U.Pairwise Disjoint) (hl : U.length ≤ S)
    (hf : ∀ i t, |f i t| ≤ 1) :
    |hGap H r p (m+1) U f| ≤ (9*a+18*(b+c))*hMean H univ p +
      9*v*(√(S:ℝ)*√(hMean H univ p)) := by
  apply sorted_bound D E hs hl hf
  intro V g hsv hnv hlen _ hu
  have ht := below_whole H (footprint V) E.hp.le (by linarith [D.upper])
  have := E.ha
  have := E.rankNN
  have := E.lossNN
  refine (direct_sorted D E hv hsr hsv hnv hu).trans ?_
  gcongr

theorem direct_total (hs : U.Pairwise Disjoint) (hl : U.length ≤ S)
    (hf : ∀ i t, |f i t| ≤ 1) :
    |hGap H r p (m+1) U f| ≤
      9*A*√(hMean H univ p) + 18*(b+c)*hMean H univ p +
        9*v*(√(S:ℝ)*√(hMean H univ p)) := by
  obtain ⟨P⟩ := D.family [] (by simp)
  have hn : (univ : Finset α).Nonempty := card_pos.mp (by
    rw [card_univ]
    exact (Nat.succ_pos m).trans_le P.finish.valid)
  have h := mul_le_mul_of_nonneg_right (E.endpoint univ hn) (Real.sqrt_nonneg (hMean H univ p))
  have hh : a * hMean H univ p ≤ A*√(hMean H univ p) := by
    rw [mul_comm _ a,mul_assoc,Real.mul_self_sqrt (h_positive H D.legal E.hp D.upper hn).le] at h
    exact h
  exact (direct_joint D E hv hsr hs hl hf).trans (add_le_add (by linarith only [hh]) le_rfl)

omit D E hv hsr in
theorem direct_load_joint {C e W d : ℝ} (h : NormalizedLoad H r w m B k p W d C e)
    (hd : loadScale C e ≤ 1) (hD : 100000^2 ≤ d)
    (hr : RankOf H r) (hl : ∀ x, Legal H {x}) (hw : ExtendsFree H w)
    (hv : 0 < v) (hv' : v ≤ 1) (ht : 1+4098*p*center α p ≤ v/2*√(center α p))
    (hvar : ∀ F, (freeWeight H F).spread p ≤ hMean H F p * (v/4096)^2)
    (hs : U.Pairwise Disjoint) (hlen : U.length ≤ S) (hf : ∀ i t, |f i t| ≤ 1) :
    |hGap H r p (m+1) U f| ≤
      9*rankScale d*√(hMean H univ p) + 36*loadScale C e^2*hMean H univ p +
        9*(v*√(S:ℝ))*√(hMean H univ p) := by
  obtain ⟨P,Q⟩ := load_family (normalized_test h hd hD) hr hl hw
  have hsrc (F : Finset α) (_ : F.Nonempty) :
      sourceCost (freeWeight H F) m p ≤ v*√(hMean H F p) :=
    (score_scale _ h.hp h.hu h.level (by linarith [h.size]) hv hv' ht (hvar F)).1
  have h1 : (1:ℝ) ≤ B := by exact_mod_cast h.base
  have h2 : loadScale C e^2 / B ≤ loadScale C e^2 :=
    div_le_self (sq_nonneg _) h1
  have h3 := mul_le_mul_of_nonneg_right h2 h.mass.le
  exact (direct_total P Q hv.le hsrc hs hlen hf).trans (by linarith only [h3])

omit D E hv hsr in
theorem direct_load {C e W d : ℝ} (h : NormalizedLoad H r w m B k p W d C e)
    (hd : loadScale C e ≤ 1) (hD : 100000^2 ≤ d)
    (hr : RankOf H r) (hl : ∀ x, Legal H {x}) (hw : ExtendsFree H w)
    (hv : 0 < v) (hv' : v ≤ 1) (ht : 1+4098*p*center α p ≤ v/2*√(center α p))
    (hvar : ∀ F, (freeWeight H F).spread p ≤ hMean H F p * (v/4096)^2)
    (hs : U.Pairwise Disjoint) (hlen : U.length ≤ S) :
    hDistance H r p (m+1) U ≤
      9*rankScale d*√(hMean H univ p) + 36*loadScale C e^2*hMean H univ p +
        9*(v*√(S:ℝ))*√(hMean H univ p) := by
  unfold hDistance
  apply slice_conditional (Q := hProduct H p U)
  exact fun _ hf => direct_load_joint h hd hD hr hl hw hv hv' ht hvar hs hlen hf

end
end Conditioning.Bridges
