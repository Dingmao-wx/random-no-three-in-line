import ProductShift

/-! Commute a uniform sample and a finite list of independent Poisson means.
The rank can be translated in either direction before applying any readout. -/
namespace Conditioning.Bridges
open Filter Topology Finset Real Decouple Stein Slices
noncomputable section
open scoped Classical
variable {α : Type*} [DecidableEq α] [Fintype α] {m B k S : ℕ}
variable {p a b c δ A : ℝ}
variable {H : Finset (Finset α)} {r : Finset α → ℕ} {w : Score α}
variable {U : List (Finset α)} {F : Finset α} {f : ℕ → List ℕ → ℝ}

omit [DecidableEq α] in
theorem level_unit (hm : m ≤ Fintype.card α) {g : Finset α → ℝ} (hg : ∀ s, |g s| ≤ 1) :
    |slice univ m g| ≤ 1 :=
  (level_abs m g).trans ((level_mono (g := fun _ => 1) (fun s _ => hg s)).trans_eq
    (slice_const _ (by simpa using hm) _))

omit [DecidableEq α] in
theorem mean_slice {μ : ℝ} (hμ : 0 ≤ μ) (m : ℕ) {g : Finset α → ℕ → ℝ}
    (hg : ∀ s i, |g s i| ≤ 1) :
    slice univ m (fun s => Stein.mean μ (g s)) =
      Stein.mean μ (fun i => slice univ m (fun s => g s i)) := by
  have hs := hasSum_sum (s := (univ : Finset α).powersetCard m)
    (fun s _ => unit_series hμ (hg s))
  have ht := hs.mul_right (((univ : Finset α).card.choose m:ℝ)⁻¹)
  simp only [slice,Stein.mean,div_eq_mul_inv,← mul_sum,mul_assoc] at ht ⊢
  exact ht.tsum_eq.symm

theorem product_slice (hp : 0 ≤ p) (hu : p ≤ 1) (m : ℕ)
    {g : Finset α → List ℕ → ℝ} (hg : ∀ s t, |g s t| ≤ 1) :
    slice univ m (fun s => hProduct H p U (g s)) =
      hProduct H p U (fun t => slice univ m (fun s => g s t)) := by
  induction U generalizing g with
  | nil => rfl
  | cons F U ih =>
    have hm : 0 ≤ hMean H F p := total_pos _ hp hu
    let Z := fun s t => Stein.mean (hMean H F p) (fun i => g s (i::t))
    have hz : ∀ s t, |Z s t| ≤ 1 := fun _ _ => Square.mean_unit hm (fun _ => hg _ _)
    simp only [hProduct]
    refine (ih hz).trans ?_
    congr 1
    funext t
    exact mean_slice hm m (g := fun s i => g s (i::t)) (fun _ _ => hg _ _)

theorem integer_translation (D : ListMoves H r m p a b c) (i j : ℤ)
    {g : ℤ → ℝ} (hg : ∀ i, |g i| ≤ 1) :
    |slice univ (m+1) (fun s => g ((r s:ℤ)+i)) -
      slice univ (m+1) (fun s => g ((r s:ℤ)+j))| ≤ a*|(i:ℝ)-j|+4*b := by
  have h (x y : ℤ) (hxy : x ≤ y) :
      |slice univ (m+1) (fun s => g ((r s:ℤ)+x)) -
        slice univ (m+1) (fun s => g ((r s:ℤ)+y))| ≤ a*|(x:ℝ)-y|+4*b := by
    have hv := rank_translation D (y-x).toNat (g := fun n => g ((n:ℤ)+x)) (fun _ => hg _)
    have he (n : ℕ) : ((n+(y-x).toNat:ℕ):ℤ)+x = (n:ℤ)+y := by omega
    have hn : ((y-x).toNat:ℝ) = |(x:ℝ)-y| := by
      rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Int.cast_le.mpr hxy))]
      exact_mod_cast (show ((y-x).toNat:ℤ) = y-x by omega)
    simp only [he,hn] at hv
    exact hv
  rcases le_total i j with h'|h'
  · exact h i j h'
  rw [abs_sub_comm,abs_sub_comm (i:ℝ)]
  exact h j i h'

end
end Conditioning.Bridges
