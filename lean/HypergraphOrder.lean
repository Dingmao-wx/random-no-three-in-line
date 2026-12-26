import RegionOrder

/-! The list law for arbitrary hosts. Sort by the expected count, including tied means. -/
namespace Conditioning.Bridges
open Finset Real Decouple Stein Slices
noncomputable section
open scoped Classical
variable {α : Type*} [DecidableEq α] [Fintype α] {m K J B k S : ℕ}
variable {p a b c d t R δ A : ℝ}
variable (H : Finset (Finset α)) (r : Finset α → ℕ)
variable {G : Links α K} {w v : Score α}
variable {U : List (Finset α)} {F : Finset α} {f : ℕ → List ℕ → ℝ}

def hMean (F : Finset α) (p : ℝ) := (freeWeight H F).total p

def hCounts (U : List (Finset α)) (s : Finset α) :=
  U.map (fun F => number H F s)

def hProduct (p : ℝ) : List (Finset α) → (List ℕ → ℝ) → ℝ
  | [], g => g []
  | F::U, g => hProduct p U (fun t => Stein.mean (hMean H F p) (fun i => g (i::t)))

def hDistance (p : ℝ) (m : ℕ) (U : List (Finset α)) :=
  sliceTV m r (hCounts H U) (fun D => hProduct H p U (Stein.event D))

theorem h_positive (hl : ∀ x, Legal H {x}) (hp : 0 < p) (hu : p ≤ 1/2)
    (hF : F.Nonempty) : 0 < hMean H F p := by
  obtain ⟨x,hx⟩ := hF
  have hi : x ∈ iso H {x} := by
    refine mem_sdiff.mpr ⟨mem_singleton_self _,?_⟩
    intro h
    obtain ⟨_,e,he,hs,_⟩ := mem_filter.mp h
    exact hl x e he hs
  have hq : 0 < 1-p := by linarith
  rw [hMean,Score.total,avg]
  apply sum_pos' (fun s _ => mul_nonneg (by unfold bernWeight; positivity)
    (out_nonneg _ hp.le _))
  refine ⟨∅,mem_powerset.mpr (empty_subset _),mul_pos (by unfold bernWeight; positivity) ?_⟩
  apply sum_pos' (fun _ _ => (freeWeight H F).mass_pos hp.le ..)
  exact ⟨x,mem_univ _,by simp [Score.mass,freeWeight,hx,hi,hp]⟩

def nonemptyList (U : List (Finset α)) := U.filter (fun R => decide (R ≠ ∅))

def restoreZeros : List (Finset α) → List ℕ → List ℕ
  | [], _ => []
  | R::T, x => if R = ∅ then 0 :: restoreZeros T x else x.headD 0 :: restoreZeros T x.tail

omit [Fintype α] in
theorem nonemptyList_counts (U : List (Finset α)) (s : Finset α) :
    restoreZeros U (hCounts H (nonemptyList U) s) = hCounts H U s := by
  induction U with
  | nil => rfl
  | cons R T ih =>
    by_cases he : R = ∅
    · subst R
      simpa only [restoreZeros,nonemptyList,hCounts,List.filter_cons,List.map_cons,number,
        empty_inter,card_empty,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,
        if_false,if_true,List.cons.injEq,true_and] using ih
    simp [nonemptyList,hCounts] at ih
    simp [nonemptyList,restoreZeros,hCounts,he,ih]

theorem nonemptyList_product (U : List (Finset α)) (p : ℝ) (g : List ℕ → ℝ) :
    hProduct H p (nonemptyList U) (fun v => g (restoreZeros U v)) = hProduct H p U g := by
  induction U generalizing g with
  | nil => rfl
  | cons R T ih =>
    by_cases he : R = ∅
    · subst R
      have hz : hMean H (∅ : Finset α) p = 0 := by
        rw [hMean,← Score.incoming_mean,← avg_const p 0 (univ : Finset α)]
        apply avg_congr
        intro s _
        simp [free_in,number]
      have hh := ih (fun t => g (0::t))
      simpa [nonemptyList,restoreZeros,hProduct,hz,Square.mean_zero] using hh
    have hh := ih (fun t => Stein.mean (hMean H R p) (fun j => g (j::t)))
    simpa [nonemptyList,restoreZeros,hProduct,he] using hh

theorem h_transport {V : List (Finset α)} (h : U.Perm V)
    (hp : ∀ R ∈ U, 0 < hMean H R p) :
    ∃ g : List ℕ → List ℕ, (∀ s, g (hCounts H V s) = hCounts H U s) ∧
      ∀ f : List ℕ → ℝ, (∀ t, |f t| ≤ 1) →
        hProduct H p V (fun t => f (g t)) = hProduct H p U f := by
  induction h with
  | nil => exact ⟨id,fun _ => rfl,fun _ _ => rfl⟩
  | cons R h ih =>
    obtain ⟨g,he,hh⟩ := ih (fun S hS => hp S (List.mem_cons_of_mem R hS))
    refine ⟨fun t => t.headD 0 :: g t.tail,fun s => congrArg (List.cons _) (he s),?_⟩
    intro f hf
    exact hh (fun t => Stein.mean (hMean H R p) (fun j => f (j::t)))
      (fun t => mean_le (hp R (by simp)) (fun _ => hf _))
  | swap R S T =>
    refine ⟨fun t => t.tail.headD 0 :: t.headD 0 :: t.tail.tail, fun _ => rfl,?_⟩
    intro f hf
    simp only [hProduct,List.tail_cons,List.headD_cons]
    congr 1
    funext t
    exact exchange_means (hp R (by simp)) (hp S (by simp))
      (g := fun i j => f (j::i::t)) (fun _ _ => hf _)
  | trans h h' ih ih' =>
    obtain ⟨g,he,hh⟩ := ih hp
    obtain ⟨g',he',hh'⟩ := ih' (fun S hS => hp S (h.mem_iff.mpr hS))
    exact ⟨fun t => g (g' t),fun s => (congrArg g (he' s)).trans (he s),
      fun f hf => (hh' (fun t => f (g t)) (fun _ => hf _)).trans (hh f hf)⟩

def hOrdered (p : ℝ) (U : List (Finset α)) :=
  U.Pairwise (fun R S => hMean H R p ≤ hMean H S p)

theorem h_sort (p : ℝ) (U : List (Finset α)) :
    ∃ V : List (Finset α), U.Perm V ∧ hOrdered H p V := by
  let cmp := fun R S : Finset α => decide (hMean H R p ≤ hMean H S p)
  refine ⟨U.mergeSort cmp,(List.mergeSort_perm U cmp).symm,?_⟩
  have ht : ∀ R S T, cmp R S → cmp S T → cmp R T := by
    simp only [cmp,decide_eq_true_eq]
    exact fun _ _ _ => le_trans
  have hc : ∀ R S, (cmp R S || cmp S R) = true := by
    simp only [cmp,Bool.or_eq_true,decide_eq_true_eq]
    exact fun _ _ => le_total _ _
  exact (List.sorted_mergeSort ht hc U).imp (fun h => of_decide_eq_true h)


end
end Conditioning.Bridges
