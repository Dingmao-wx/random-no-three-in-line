import ResetChannel

/-! Successive Poisson replacement on a finite hypergraph with separate scores. -/
namespace Conditioning.Bridges
open Finset Real Decouple Stein Slices
noncomputable section
open scoped Classical
variable {α : Type*} [DecidableEq α] [Fintype α] {m K J B k S : ℕ}
variable {p a b c d t R δ A : ℝ}
variable (H : Finset (Finset α)) (r : Finset α → ℕ)
variable {G : Links α K} {w v : Score α}
variable {U : List (Finset α)} {F : Finset α} {f : ℕ → List ℕ → ℝ}

omit [Fintype α] in
theorem h_read (U : List (Finset α)) (s : Finset α) :
    readList (observe H r (tally U.get) s) = hCounts H U s := by
  have he := List.map_ofFn U.get (fun R => number H R s)
  rw [List.ofFn_get] at he
  exact he.symm

omit [Fintype α] [DecidableEq α] in
theorem h_separate (hs : U.Pairwise Disjoint) : Separate U.get := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with h|h
  · exact List.pairwise_iff_get.mp hs i j h
  exact (List.pairwise_iff_get.mp hs j i h).symm

omit [Fintype α] in
theorem h_update (F : Finset α) (U : List (Finset α)) (s : Finset α)
    (j : ℕ) (f : ℕ → List ℕ → ℝ) :
    let x := observe H r (tally (F::U).get) s
    listTest (F::U).length f ((axis (some (0 : Fin (U.length+1)))).set x j) =
      f (r s) (j :: hCounts H U s) := by
  have he := h_read H r U s
  change f (r s) (List.ofFn (n := U.length+1) _) = _
  rw [List.ofFn_succ]
  rw [← he]
  congr 2


def hGap (p : ℝ) (m : ℕ) (U : List (Finset α)) (f : ℕ → List ℕ → ℝ) :=
  slice univ m (fun s => f (r s) (hCounts H U s)) -
    slice univ m (fun s => hProduct H p U (f (r s)))

structure ListMoves (m : ℕ) (p a b c : ℝ) : Prop where
  upper : p ≤ 1/2
  rank : RankOf H r
  legal : ∀ x, Legal H {x}
  family : ∀ V : List (Finset α), V.Pairwise Disjoint →
    Nonempty (Moves (observe H r (tally V.get)) (axes (Option (Fin V.length))) none
      (directions (List.finRange V.length)) m p a b c)

variable {H r}
section
variable (D : ListMoves H r m p a b c)
variable (E : ChannelBounds H m B k p a b c A δ)
include D E

set_option maxHeartbeats 600000 in
theorem moves_head_local (hs : (F::U).Pairwise Disjoint)
    (hn : ∀ T ∈ F::U, T.Nonempty) (hl : (F::U).length ≤ S)
    (ho : hOrdered H p (F::U)) (hf : ∀ i t, |f i t| ≤ 1) :
    |slice univ (m+1) (fun s => f (r s) (hCounts H (F::U) s)) -
      slice univ (m+1) (fun s => Stein.mean (hMean H F p)
        (fun j => f (r s) (j :: hCounts H U s)))| ≤ channelLoss S k 1 (√(hMean H F p)*a) δ := by
  have hm : ∀ T ∈ F::U, hMean H F p ≤ hMean H T p := by
    intro T ht
    rcases List.mem_cons.mp ht with rfl|ht
    · exact le_rfl
    exact (List.pairwise_cons.mp ho).1 _ ht
  obtain ⟨P⟩ := D.family (F::U) hs
  have hh := moves_coordinate_local (F::U).get (List.finRange (F::U).length) D.rank D.legal P E
    (h_separate hs) List.mem_finRange (fun i => hn _ (List.get_mem _ i))
    (List.length_finRange.le.trans hl) (0 : Fin (U.length+1))
    (fun i => hm _ (List.get_mem _ i))
    (g := listTest (F::U).length f) (fun _ => hf _ _)
  have h₁ (s) : listTest (F::U).length f (observe H r (tally (F::U).get) s) =
      f (r s) (hCounts H (F::U) s) := by rw [listTest,h_read]; rfl
  simpa only [sample,law,LinearMap.coe_mk,AddHom.coe_mk,h₁,replaceAt,h_update,
    List.get_cons_zero] using hh

theorem moves_head (hs : (F::U).Pairwise Disjoint)
    (hn : ∀ T ∈ F::U, T.Nonempty) (hl : (F::U).length ≤ S)
    (ho : hOrdered H p (F::U)) (hf : ∀ i t, |f i t| ≤ 1) :
    |slice univ (m+1) (fun s => f (r s) (hCounts H (F::U) s)) -
      slice univ (m+1) (fun s => Stein.mean (hMean H F p)
        (fun j => f (r s) (j :: hCounts H U s)))| ≤ unitLoss S k A δ := by
  have hS : 1 ≤ S := le_trans (by simp : 1 ≤ (F::U).length) hl
  exact (moves_head_local D E hs hn hl ho hf).trans
    (channel_mono hS (E.endpoint _ (hn F (by simp))) E.positive.le)

theorem moves_sorted (hs : U.Pairwise Disjoint) (hn : ∀ T ∈ U, T.Nonempty)
    (hl : U.length ≤ S) (ho : hOrdered H p U) (hf : ∀ i t, |f i t| ≤ 1) :
    |hGap H r p (m+1) U f| ≤ U.length * unitLoss S k A δ := by
  induction U generalizing f with
  | nil => simp [hGap,hCounts,hProduct]
  | cons F U ih =>
    let g := fun i t => Stein.mean (hMean H F p) (fun j => f i (j::t))
    have hp := h_positive H D.legal E.hp D.upper (hn F (by simp))
    have hg : ∀ i t, |g i t| ≤ 1 := fun _ _ => mean_le hp (fun _ => hf _ _)
    have hh := moves_head D E hs hn hl ho hf
    have ht := ih (List.pairwise_cons.mp hs).2 (fun T hT => hn T (List.mem_cons_of_mem F hT))
      ((show U.length ≤ (F::U).length by simp).trans hl) (List.pairwise_cons.mp ho).2 hg
    rw [hGap,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm ((U.length:ℝ) * _)]
    exact (abs_sub_le _ (slice univ (m+1) (fun s => g (r s) (hCounts H U s))) _).trans
      (add_le_add hh ht)

theorem sorted_bound {R : ℝ} (hs : U.Pairwise Disjoint) (hl : U.length ≤ S)
    (hf : ∀ i t, |f i t| ≤ 1)
    (h : ∀ (V : List (Finset α)) (g : ℕ → List ℕ → ℝ), V.Pairwise Disjoint →
      (∀ T ∈ V, T.Nonempty) → V.length ≤ S → hOrdered H p V → (∀ i t, |g i t| ≤ 1) →
      |hGap H r p (m+1) V g| ≤ R) :
    |hGap H r p (m+1) U f| ≤ R := by
  obtain ⟨V,hV,ho⟩ := h_sort H p (nonemptyList U)
  have hne : ∀ T ∈ nonemptyList U, T.Nonempty := fun _ hT =>
    nonempty_iff_ne_empty.mpr (of_decide_eq_true (List.mem_filter.mp hT).2)
  have hnv : ∀ T ∈ V, T.Nonempty := fun _ hT => hne _ (hV.mem_iff.mpr hT)
  have hsv : V.Pairwise Disjoint :=
    (hV.pairwise_iff (fun h => Disjoint.symm h)).mp (hs.filter _)
  have hv : V.length ≤ S := hV.length_eq.symm.le.trans ((List.length_filter_le _ U).trans hl)
  obtain ⟨g,hg,he⟩ := h_transport H hV (fun T hT => h_positive H D.legal E.hp D.upper (hne T hT))
  let u := fun i t => f i (restoreZeros U (g t))
  have hu : ∀ i t, |u i t| ≤ 1 := fun _ _ => hf _ _
  have hpo (i : ℕ) : hProduct H p V (u i) = hProduct H p U (f i) :=
    (he (fun t => f i (restoreZeros U t)) (fun _ => hf _ _)).trans (nonemptyList_product H U _ _)
  have hgap : hGap H r p (m+1) U f = hGap H r p (m+1) V u := by
    have htst (s : Finset α) : u (r s) (hCounts H V s) = f (r s) (hCounts H U s) := by
      simp only [u,hg,nonemptyList_counts]
    simp only [hGap,hpo,htst]
  rw [hgap]
  exact h V u hsv hnv hv ho hu

theorem moves_joint (hs : U.Pairwise Disjoint) (hl : U.length ≤ S)
    (hf : ∀ i t, |f i t| ≤ 1) :
    |hGap H r p (m+1) U f| ≤ S * unitLoss S k A δ := by
  apply sorted_bound D E hs hl hf
  intro V g hsv hnv hv ho hu
  exact (moves_sorted D E hsv hnv hv ho hu).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hv) (unit_loss_nn S k E.amp E.positive.le))

theorem moves_conditional (hs : U.Pairwise Disjoint) (hl : U.length ≤ S) :
    hDistance H r p (m+1) U ≤ S * unitLoss S k A δ := by
  unfold hDistance
  apply slice_conditional (Q := hProduct H p U)
  exact fun _ hf => moves_joint D E hs hl hf

end

variable (D : ResetData H r G w v m p R d t a b c)
variable (L : Links α J) (hd : Detects H L (white α)) (hr : ∀ y, row L y ≤ R)
variable (E : ChannelBounds H m B k p a b c A δ)
theorem resetFamily (D : ResetData H r G w v m p R d t a b c)
    (L : Links α J) (hd : Detects H L (white α)) (hr : ∀ y, row L y ≤ R) :
    ListMoves H r m p a b c :=
  ⟨D.start.hu,D.rank,D.legal,fun V h => ⟨resetMoves (tally V.get) D L hd hr
    (tally_display V.get (h_separate h) _ List.mem_finRange)⟩⟩

include D L hd hr E

theorem reset_head (hs : (F::U).Pairwise Disjoint)
    (hn : ∀ T ∈ F::U, T.Nonempty) (hl : (F::U).length ≤ S)
    (ho : hOrdered H p (F::U)) (hf : ∀ i t, |f i t| ≤ 1) :
    |slice univ (m+1) (fun s => f (r s) (hCounts H (F::U) s)) -
      slice univ (m+1) (fun s => Stein.mean (hMean H F p)
        (fun j => f (r s) (j :: hCounts H U s)))| ≤ unitLoss S k A δ :=
  moves_head (resetFamily D L hd hr) E hs hn hl ho hf

theorem reset_sorted (hs : U.Pairwise Disjoint) (hn : ∀ T ∈ U, T.Nonempty)
    (hl : U.length ≤ S) (ho : hOrdered H p U) (hf : ∀ i t, |f i t| ≤ 1) :
    |hGap H r p (m+1) U f| ≤ U.length * unitLoss S k A δ :=
  moves_sorted (resetFamily D L hd hr) E hs hn hl ho hf

theorem reset_joint (hs : U.Pairwise Disjoint) (hl : U.length ≤ S)
    (hf : ∀ i t, |f i t| ≤ 1) :
    |hGap H r p (m+1) U f| ≤ S * unitLoss S k A δ :=
  moves_joint (resetFamily D L hd hr) E hs hl hf

theorem reset_conditional (hs : U.Pairwise Disjoint) (hl : U.length ≤ S) :
    hDistance H r p (m+1) U ≤ S * unitLoss S k A δ :=
  moves_conditional (resetFamily D L hd hr) E hs hl

end
end Conditioning.Bridges
