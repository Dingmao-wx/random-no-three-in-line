import RankTranslation

/-! A bounded-test comparison with an independent uniform residue, valid on
any list of disjoint regions including empty ones. -/
namespace Conditioning.Bridges
open Finset Real Decouple Stein Slices
noncomputable section
open scoped Classical
variable {α : Type*} [DecidableEq α] [Fintype α] {m K J B k S : ℕ}
variable {p a b c d t R δ A : ℝ}
variable (H : Finset (Finset α)) (r : Finset α → ℕ)
variable {G : Links α K} {w v : Score α}
variable {U : List (Finset α)} {F : Finset α} {f : ℕ → List ℕ → ℝ}

variable {H r} {q : ℕ}

theorem rank_uniform_mod (D : ListMoves H r m p a b c) (ha : 0 ≤ a) (hq : 0 < q)
    {g : ℕ → ℝ} (hg : ∀ i, |g i| ≤ 1) :
    |slice univ (m+1) (fun s => g (r s%q)) - (∑ j ∈ range q, g j)/q| ≤ a*q + 4*b := by
  let P := law r (m+1)
  let G := fun j i => g ((i+j)%q)
  have hj (j : ℕ) (h : j ∈ range q) : |P (G 0) - P (G j)| ≤ a*q + 4*b := by
    have hu := rank_translation D j (g := fun i => g (i%q)) (fun _ => hg _)
    exact hu.trans (add_le_add (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (mem_range.mp h).le) ha) le_rfl)
  have he : (∑ j ∈ range q, G j) = fun _ => ∑ j ∈ range q, g j := by
    funext i
    simp only [sum_apply,G,periodic_sum]
  have hv : m+1 ≤ (univ : Finset α).card := by
    obtain ⟨L⟩ := D.family [] (by simp)
    rw [card_univ]
    exact L.finish.valid
  have hp : P (∑ j ∈ range q, G j) = ∑ j ∈ range q, g j := by
    rw [he]
    exact slice_const univ hv _
  have hh := (abs_sum_le_sum_abs ..).trans (sum_le_sum hj)
  rw [sum_sub_distrib,sum_const,← map_sum,hp,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul] at hh
  change |P (G 0) - _| ≤ _
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (q:ℝ))
  have he' : ∀ x : ℝ, (q:ℝ)*|x| = |(q:ℝ)*x| := by
    intro x
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q)]
  rw [he',mul_sub,mul_div_cancel₀ _ (by positivity : (q:ℝ) ≠ 0)]
  exact hh

theorem product_unit (H : Finset (Finset α)) (U : List (Finset α))
    (hp : 0 ≤ p) (hu : p ≤ 1) {g : List ℕ → ℝ} (hg : ∀ x, |g x| ≤ 1) :
    |hProduct H p U g| ≤ 1 := by
  induction U generalizing g with
  | nil => exact hg []
  | cons F U ih =>
    rw [hProduct]
    apply ih
    exact fun _ => Square.mean_unit (total_pos (freeWeight H F) hp hu) (fun _ => hg _)

theorem joint_residue (D : ListMoves H r m p a b c)
    (E : ChannelBounds H m B k p a b c A δ) (hq : 0 < q)
    (hs : U.Pairwise Disjoint) (hlen : U.length ≤ S) (hf : ∀ i t, |f i t| ≤ 1) :
    |slice univ (m+1) (fun s => f (r s%q) (hCounts H U s)) -
      (∑ j ∈ range q, hProduct H p U (f j))/q| ≤
      S * unitLoss S k A δ + (a*q + 4*b) := by
  have hh := moves_joint D E hs hlen (f := fun i t => f (i%q) t) (fun _ _ => hf _ _)
  have hv := rank_uniform_mod D E.ha hq (g := fun j => hProduct H p U (f j))
    (fun j => product_unit H U E.hp.le (by linarith [D.upper]) (hf j))
  exact (abs_sub_le _ _ _).trans (add_le_add hh hv)

theorem single_residue {W D : ℝ} (ht : LoadTest H r (singleScore H) m B k p W D A δ)
    (hRank : RankOf H r) (hl : ∀ x, Legal H {x}) (hq : 0 < q)
    (hs : U.Pairwise Disjoint) (hlen : U.length ≤ S) (hf : ∀ i t, |f i t| ≤ 1) :
    |slice univ (m+1) (fun s => f (r s%q) (hCounts H U s)) -
      (∑ j ∈ range q, hProduct H p U (f j))/q| ≤
      S * unitLoss S k A δ + (endpointPrice H (singleScore H) m p*q + 4*δ^2) := by
  obtain ⟨h₀,h₁⟩ := load_family ht hRank hl (single_extends H)
  exact joint_residue h₀ h₁ hq hs hlen hf

end
end Conditioning.Bridges
