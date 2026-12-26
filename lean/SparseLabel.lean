import RegionalPrice

/-! A direct estimate when the mean is small, for arbitrary labels and list lengths. -/
namespace Conditioning.Bridges
open Filter Topology Finset Real Decouple Stein Slices
noncomputable section
open scoped Classical
variable {α : Type*} [DecidableEq α] [Fintype α] {m B k S : ℕ}
variable {p a b c δ A : ℝ}
variable {H : Finset (Finset α)} {r : Finset α → ℕ} {w : Score α}
variable {U : List (Finset α)} {F : Finset α} {f : ℕ → List ℕ → ℝ}

def emptyCounts (U : List (Finset α)) := U.map (fun _ => (0:ℕ))

theorem mean_at_zero {μ : ℝ} (hμ : 0 ≤ μ) {g : ℕ → ℝ} (hg : ∀ j, |g j| ≤ 1) :
    |g 0 - Stein.mean μ g| ≤ 2*μ := by
  rcases hμ.eq_or_lt with h|h
  · simp [← h,Square.mean_zero]
  have hs := (hasSum_nat_add_iff' 1).mpr (mean_sum h hg)
  have ht := (hasSum_nat_add_iff' 1).mpr (poisson_total μ)
  rw [sum_range_one] at hs ht
  have hv : |Stein.mean μ g - poissonMass μ 0*g 0| ≤ 1-poissonMass μ 0 := by
    refine abs_le.mpr ⟨hasSum_le ?_ ht.neg hs,hasSum_le ?_ hs ht⟩
    · intro j
      simpa using mul_le_mul_of_nonneg_left (abs_le.mp (hg (j+1))).1 (pm_pos h (j+1)).le
    exact fun j => mul_le_of_le_one_right (pm_pos h _).le (abs_le.mp (hg _)).2
  have h0 : 0 ≤ 1-poissonMass μ 0 := (abs_nonneg _).trans hv
  have h1 : 1-poissonMass μ 0 ≤ μ := by
    simp [poissonMass]
    linarith [Real.add_one_le_exp (-μ)]
  have he : |g 0-poissonMass μ 0*g 0| ≤ 1-poissonMass μ 0 := by
    rw [← one_mul (g 0),← mul_assoc, mul_one,← sub_mul,abs_mul,abs_of_nonneg h0]
    exact mul_le_of_le_one_right h0 (hg 0)
  rw [abs_sub_comm] at hv
  exact (abs_sub_le _ _ _).trans ((add_le_add he hv).trans (by linarith))

theorem product_empty (hp : 0 ≤ p) (hu : p ≤ 1) (hs : U.Pairwise Disjoint)
    {g : List ℕ → ℝ} (hg : ∀ t, |g t| ≤ 1) :
    |g (emptyCounts U) - hProduct H p U g| ≤ 2*hMean H (footprint U) p := by
  induction U generalizing g with
  | nil =>
    simp only [emptyCounts,List.map_nil,hProduct,sub_self,abs_zero]
    exact mul_nonneg (by norm_num) (total_pos _ hp hu)
  | cons F U ih =>
    let v := fun t => Stein.mean (hMean H F p) (fun j => g (j::t))
    have ht : 0 ≤ hMean H F p := total_pos _ hp hu
    have hv : ∀ t, |v t| ≤ 1 := fun _ => Square.mean_unit ht (fun _ => hg _)
    rw [hMean_cons hs,mul_add]
    exact (abs_sub_le _ (v (emptyCounts U)) _).trans (add_le_add
      (mean_at_zero ht (g := fun j => g (j::emptyCounts U)) (fun _ => hg _))
      (ih (List.pairwise_cons.mp hs).2 hv))

omit [Fintype α] in
theorem sample_empty (s : Finset α) {g : List ℕ → ℝ} (hg : ∀ t, |g t| ≤ 1) :
    |g (hCounts H U s) - g (emptyCounts U)| ≤
      2 * (freeWeight H (footprint U)).incoming s := by
  rw [free_in]
  by_cases hz : number H (footprint U) s = 0
  · have he : hCounts H U s = emptyCounts U := by
      apply List.map_congr_left
      intro F hF
      have h : F ⊆ footprint U := fun x hx =>
        mem_biUnion.mpr ⟨F,List.mem_toFinset.mpr hF,hx⟩
      exact Nat.eq_zero_of_le_zero ((card_le_card
        (inter_subset_inter h (Subset.refl (iso H s)))).trans_eq hz)
    rw [he,sub_self,abs_zero,hz,Nat.cast_zero,mul_zero]
  have h1 : (1:ℝ) ≤ number H (footprint U) s := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
  exact (abs_sub ..).trans ((add_le_add (hg _) (hg _)).trans (by linarith))

theorem sparse_joint (H : Finset (Finset α)) (r : Finset α → ℕ)
    (h : Central α p m) (hs : U.Pairwise Disjoint) :
    ∀ f : ℕ → List ℕ → ℝ, (∀ i t, |f i t| ≤ 1) →
      |hGap H r p m U f| ≤ 4098 * hMean H (footprint U) p := by
  intro f hf
  let v := freeWeight H (footprint U)
  have hh := incoming_slice v h
  have hb (s : Finset α) :
      |f (r s) (hCounts H U s) - hProduct H p U (f (r s))| ≤
      2*v.incoming s + 2*hMean H (footprint U) p :=
    (abs_sub_le _ (f (r s) (emptyCounts U)) _).trans (add_le_add
      (sample_empty s (hf _)) (product_empty h.hp (by linarith [h.hu]) hs (hf _)))
  rw [hGap,← level_sub]
  refine (level_abs ..).trans ((level_mono (fun s _ => hb s)).trans ?_)
  rw [level_add,level_scale,slice_const _ (by simpa using h.valid)]
  change 2 * slice univ m v.incoming + 2 * v.total p ≤ 4098 * v.total p
  linarith only [hh]

theorem sparse_label (H : Finset (Finset α)) (r : Finset α → ℕ)
    (h : Central α p m) (hs : U.Pairwise Disjoint) :
    hDistance H r p m U ≤ 4098 * hMean H (footprint U) p := by
  unfold hDistance
  apply slice_conditional (Q := hProduct H p U)
  exact sparse_joint H r h hs

end
end Conditioning.Bridges
