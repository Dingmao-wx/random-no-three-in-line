import SuffixPrice

/-! Uniformity over all disjoint lists of length at most S. -/
namespace Conditioning.Bridges
open Finset Real Decouple Stein Slices Square RandomGrid
noncomputable section
open scoped Classical
variable {n K m : ℕ} {p : ℝ}
variable {c C d a b : ℝ} {U : Regions n} {R : Finset (Point n)}
variable {f : ℕ → List ℕ → ℝ}
variable {s S k B : ℕ} {δ A : ℝ}

theorem ordered_gap (hn : 0 < n) (hk : 0 < K) (hnk : K ≤ n) (hc : 0 < c)
    (hd : c ≤ d) (hC : d ≤ C) (hu : d/n ≤ 1/2) (hl : 1 < liftFloor K c C)
    (ht : 16384 ≤ (n:ℝ)^2 * (d/n)) (hm : m+1 = ⌊(n:ℝ)^2 * (d/n)⌋₊)
    (hs : U.Pairwise Disjoint) (ha : 0 < a) (hb : 0 < b)
    (hB : 0 < B) (hw : (n:ℝ)^2*(d/n) ≤ ((B:ℝ)^k)^2)
    (hδ : 0 < δ) (h1 : δ ≤ 1) (hA : A ≤ 1) (h0 : 0 ≤ A)
    (h : Scaled n K m B (d/n) a b A δ) (hlen : U.length ≤ S)
    (hf : ∀ i t, |f i t| ≤ 1) :
    |sliceGap (d/n) (m+1) U f| ≤ S * unitLoss S k A δ := by
  have hdn := hc.trans_le hd
  have hp : 0 < d/n := by positivity
  obtain ⟨V,hV,ho⟩ := order_regions (d/n) (active U)
  have hne : ∀ T ∈ active U, T.Nonempty := fun _ hT =>
    nonempty_iff_ne_empty.mpr (of_decide_eq_true (List.mem_filter.mp hT).2)
  have hnv : ∀ T ∈ V, T.Nonempty := fun _ hT => hne _ (hV.mem_iff.mpr hT)
  have hsv : V.Pairwise Disjoint :=
    (hV.pairwise_iff (fun h => Disjoint.symm h)).mp (hs.filter _)
  have hv : V.length ≤ S := hV.length_eq.symm.le.trans ((List.length_filter_le _ U).trans hlen)
  obtain ⟨g,hg,he⟩ := transport_order hV (fun T hT => region_positive (hne T hT) hp hu)
  let F := fun i t => f i (inflate U (g t))
  have htest : ∀ i t, |F i t| ≤ 1 := fun _ _ => hf _ _
  have hpo (i : ℕ) : poissonProduct (d/n) V (F i) = poissonProduct (d/n) U (f i) :=
    (he (fun t => f i (inflate U t)) (fun _ => hf _ _)).trans (active_product U _ _)
  have hgap : sliceGap (d/n) (m+1) U f = sliceGap (d/n) (m+1) V F := by
    have htst (s : Finset (Point n)) : F (M s) (countsIn V s) = f (M s) (countsIn U s) := by
      simp only [F,hg,active_counts]
    simp only [sliceGap,hpo,htst]
  rw [hgap]
  have hw' := widths_spec hp.le (by linarith : d/n ≤ 1) h1 hw hB
  exact (positive_product hn hk hnk hc hd hC hu hl ht hm hsv hnv ha hb hB k _ hw' htest).trans
    ((sum_scaled hp hu hB k hδ h1 hA h hv ho hnv).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hv) (unit_loss_nn S k h0 hδ.le)))

theorem ordered_optimum (hn : 0 < n) (hk : 0 < K) (hnk : K ≤ n) (hc : 0 < c)
    (hd : c ≤ d) (hC : d ≤ C) (hu : d/n ≤ 1/2) (hl : 1 < liftFloor K c C)
    (ht : 16384 ≤ d*n) (hs : U.Pairwise Disjoint) (ha : 0 < a) (hb : 0 < b)
    (hB : 0 < B) (hw : d*n ≤ ((B:ℝ)^k)^2)
    (hδ : 0 < δ) (h1 : δ ≤ 1) (hA : A ≤ 1) (h0 : 0 ≤ A)
    (h : Scaled n K (⌊d*n⌋₊-1) B (d/n) a b A δ) (hlen : U.length ≤ S) :
    fixedTV d U ≤ S * unitLoss S k A δ := by
  have he : (n:ℝ)^2 * (d/n) = d*n := by field_simp; ring
  have hm : 1 ≤ ⌊d*n⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hj : ⌊d*n⌋₊-1+1 = ⌊(n:ℝ)^2 * (d/n)⌋₊ := by rw [he,Nat.sub_add_cancel hm]
  unfold fixedTV
  apply slice_conditional (Q := poissonProduct (d/n) U)
  intro g hg
  have hh := ordered_gap hn hk hnk hc hd hC hu hl (he.symm ▸ ht) hj hs ha hb hB
    (he.symm ▸ hw) hδ h1 hA h0 h hlen hg
  rw [Nat.sub_add_cancel hm] at hh
  exact hh

end
end Conditioning.Bridges
