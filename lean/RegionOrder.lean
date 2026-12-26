import FixedOptimum

/-! Reorder both experiments by the same permutation, at zero cost. -/
namespace Conditioning.Bridges
open Finset Real Decouple Stein Slices Square RandomGrid
noncomputable section
open scoped Classical
variable {n K m : ℕ} {p : ℝ}
variable {c C d a b : ℝ} {U : Regions n} {R : Finset (Point n)}
variable {f : ℕ → List ℕ → ℝ}

theorem exchange_means (ha : 0 < a) (hb : 0 < b) {g : ℕ → ℕ → ℝ}
    (hg : ∀ i j, |g i j| ≤ 1) :
    Stein.mean b (fun j => Stein.mean a (fun i => g i j)) =
      Stein.mean a (fun i => Stein.mean b (fun j => g i j)) := by
  let F := fun i j => poissonMass a i * poissonMass b j * g i j
  have h := (poisson_total a).summable.mul_of_nonneg (poisson_total b).summable
    (fun i => (pm_pos ha i).le) (fun j => (pm_pos hb j).le)
  have hs : Summable (Function.uncurry F) := by
    apply Summable.of_norm_bounded _ h
    rintro ⟨i,j⟩
    change ‖poissonMass a i * poissonMass b j * g i j‖ ≤ _
    have hp := mul_nonneg (pm_pos ha i).le (pm_pos hb j).le
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hp]
    exact mul_le_of_le_one_right hp (hg i j)
  unfold Stein.mean
  convert Summable.tsum_comm (f := F) hs using 1
  · apply tsum_congr
    intro j
    rw [← tsum_mul_left]
    apply tsum_congr
    intro i
    unfold F
    ring
  · apply tsum_congr
    intro i
    rw [← tsum_mul_left]
    apply tsum_congr
    intro j
    unfold F
    ring

theorem transport_order {V : Regions n} (h : U.Perm V)
    (hp : ∀ R ∈ U, 0 < regionMean R p) :
    ∃ g : List ℕ → List ℕ, (∀ s, g (countsIn V s) = countsIn U s) ∧
      ∀ f : List ℕ → ℝ, (∀ t, |f t| ≤ 1) →
        poissonProduct p V (fun t => f (g t)) = poissonProduct p U f := by
  induction h with
  | nil => exact ⟨id,fun _ => rfl,fun _ _ => rfl⟩
  | cons R h ih =>
    obtain ⟨g,he,hh⟩ := ih (fun S hS => hp S (List.mem_cons_of_mem R hS))
    refine ⟨fun t => t.headD 0 :: g t.tail,fun s => congrArg (List.cons _) (he s),?_⟩
    intro f hf
    exact hh (fun t => Stein.mean (regionMean R p) (fun j => f (j::t)))
      (fun t => mean_le (hp R (by simp)) (fun _ => hf _))
  | swap R S T =>
    refine ⟨fun t => t.tail.headD 0 :: t.headD 0 :: t.tail.tail, fun _ => rfl,?_⟩
    intro f hf
    simp only [poissonProduct,List.tail_cons,List.headD_cons]
    congr 1
    funext t
    exact exchange_means (hp R (by simp)) (hp S (by simp))
      (g := fun i j => f (j::i::t)) (fun _ _ => hf _)
  | trans h h' ih ih' =>
    obtain ⟨g,he,hh⟩ := ih hp
    obtain ⟨g',he',hh'⟩ := ih' (fun S hS => hp S (h.mem_iff.mpr hS))
    exact ⟨fun t => g (g' t),fun s => (congrArg g (he' s)).trans (he s),
      fun f hf => (hh' (fun t => f (g t)) (fun _ => hf _)).trans (hh f hf)⟩

def increasing (p : ℝ) (U : Regions n) :=
  U.Pairwise (fun R S => regionMean R p ≤ regionMean S p)

theorem order_regions (p : ℝ) (U : Regions n) :
    ∃ V : Regions n, U.Perm V ∧ increasing p V := by
  let cmp := fun R S : Finset (Point n) => decide (regionMean R p ≤ regionMean S p)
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
