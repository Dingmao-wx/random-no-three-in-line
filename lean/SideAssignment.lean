import JointRegions

/-! Deterministic nearest-side labels and the exact cost of corner overlap. -/
namespace Conditioning.Square
open Finset Real Filter Topology RandomGrid Slices
noncomputable section
open scoped Classical
variable {n : ℕ} {d : ℕ → ℝ} {v c : ℝ}
open Arrival RandomGrid.Scan Decouple

variable {T Y p : ℝ}

def orient (n : ℕ) : ℕ → Point n ≃ Point n
  | 0 => Equiv.refl _
  | i+1 => (orient n i).trans turn

def normal (i : Fin 4) (x : Point n) := depthScale n (orient n i.val x).1.val
def tangent (i : Fin 4) (x : Point n) := unitCoord (orient n i.val x).2

def nearest (x : Point n) : Fin 4 :=
  (exists_min_image univ (fun i : Fin 4 => normal i x) univ_nonempty).choose

theorem nearest_le (x : Point n) (i : Fin 4) : normal (nearest x) x ≤ normal i x :=
  (exists_min_image univ (fun i : Fin 4 => normal i x) univ_nonempty).choose_spec.2 i (mem_univ _)

theorem orient_product (x : Point n) (p : ℝ) (i : ℕ) :
    siteProduct (orient n i x) p = siteProduct x p := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change siteProduct (turn (orient n i x)) p = _
    rw [turn_product,ih]

def rawSide (n : ℕ) (i : Fin 4) (T Y : ℝ) :=
  (univ : Finset (Point n)).filter fun x => normal i x < T ∧ tangent i x < Y

def markedSide (n : ℕ) (i : Fin 4) (T Y : ℝ) :=
  (rawSide n i T Y).filter fun x => nearest x = i

theorem raw_mean (n : ℕ) (i : Fin 4) (T Y p : ℝ) :
    regionMean (rawSide n i T Y) p = regionMean (stripSites n T Y) p := by
  rw [region_mean,region_mean,rawSide,stripSites,sum_filter,sum_filter]
  refine Fintype.sum_equiv (orient n i.val) _ _ ?_
  intro x
  rw [orient_product]
  rfl

theorem tangent_lt (i : Fin 4) (x : Point n) : tangent i x < 1 := by
  have hn := Nat.zero_lt_of_lt x.1.isLt
  exact (div_lt_one (by positivity : (0:ℝ) < n)).mpr
    (by exact_mod_cast (orient n i.val x).2.isLt)

theorem nearest_band (x : Point n) (T : ℝ) :
    x ∈ boundaryBand n T ↔ normal (nearest x) x < T := by
  rw [mem_band]
  constructor
  · rintro (h|h|h|h)
    · exact (nearest_le x 0).trans_lt h
    · exact (nearest_le x 1).trans_lt h
    · exact (nearest_le x 2).trans_lt h
    · exact (nearest_le x 3).trans_lt h
  · generalize nearest x = i
    intro h
    fin_cases i
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

theorem marked_sum (n : ℕ) (T p : ℝ) :
    (∑ i : Fin 4, regionMean (markedSide n i T 1) p) = regionMean (boundaryBand n T) p := by
  have he (i : Fin 4) : markedSide n i T 1 =
      (boundaryBand n T).filter fun x => nearest x = i := by
    ext x
    simp only [markedSide,rawSide,mem_filter,mem_univ,true_and,tangent_lt,and_true,nearest_band]
    by_cases hh : nearest x = i <;> simp [hh]
  simp_rw [he,region_mean]
  exact sum_fiberwise _ nearest _

theorem omitted_mean (n : ℕ) (i : Fin 4) (T Y p : ℝ) :
    regionMean (stripSites n T Y) p - regionMean (markedSide n i T Y) p =
      ∑ x ∈ (rawSide n i T Y).filter (fun x => nearest x ≠ i), p * siteProduct x p := by
  rw [← raw_mean n i,region_mean,region_mean,markedSide]
  exact sub_eq_of_eq_add' (sum_filter_add_sum_filter_not _ _ _).symm

theorem corner_bound (i : Fin 4) (T Y : ℝ) (hp : 0 < p) (hu : p ≤ 1/2) :
    0 ≤ regionMean (stripSites n T Y) p - regionMean (markedSide n i T Y) p ∧
    regionMean (stripSites n T Y) p - regionMean (markedSide n i T Y) p ≤
      4 * regionMean (stripSites n T 1) p - regionMean (boundaryBand n T) p := by
  have h (i : Fin 4) (Y : ℝ) : 0 ≤ regionMean (stripSites n T Y) p -
      regionMean (markedSide n i T Y) p := by
    rw [omitted_mean]
    exact sum_nonneg fun x _ => (siteProb_pos x hp hu).le
  refine ⟨h i Y,?_⟩
  have he : (∑ j : Fin 4, (regionMean (stripSites n T 1) p - regionMean (markedSide n j T 1) p)) =
      4 * regionMean (stripSites n T 1) p - regionMean (boundaryBand n T) p := by
    rw [sum_sub_distrib,marked_sum,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_ofNat]
  refine le_trans ?_ ((single_le_sum (fun j _ => h j 1) (mem_univ i)).trans_eq he)
  rw [omitted_mean,omitted_mean]
  apply sum_le_sum_of_subset_of_nonneg _ (fun x _ _ => (siteProb_pos x hp hu).le)
  intro x hx
  simp only [mem_filter,rawSide,mem_univ,true_and] at hx ⊢
  exact ⟨⟨hx.1.1,tangent_lt ..⟩,hx.2⟩

end
end Conditioning.Square
