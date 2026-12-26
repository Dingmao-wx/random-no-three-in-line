import SpatialCounts

/-! Location of the unique isolated site conditional on a total count of one. -/
namespace Conditioning.Square
open Finset Real Filter Topology RandomGrid Slices
noncomputable section
open scoped Classical
variable {n : ℕ} {d : ℕ → ℝ} {v c : ℝ}
open Arrival RandomGrid.Scan Decouple

variable {μ : ℝ}

def splitRegion (R : Finset (Point n)) (i : Fin 2) := if i = 0 then R else Rᶜ
def oneZero (i : Fin 2) : ℕ := if i = 0 then 1 else 0

def oneIn (w : Finset (Point n) → ℝ) (R : Finset (Point n)) :=
  jointRegionMass w (splitRegion R) oneZero

theorem one_in_formula (w : Finset (Point n) → ℝ) (R : Finset (Point n)) :
    oneIn w R = ∑ s ∈ (univ : Finset (Point n)).powerset.filter
      (fun s => (iso (triples n) s).card = 1 ∧ iso (triples n) s ⊆ R), w s := by
  rw [oneIn,joint_region_formula]
  apply sum_congr _ (fun _ _ => rfl)
  ext s
  simp only [mem_filter,mem_powerset,subset_univ,true_and]
  let A := iso (triples n) s
  have he : (Rᶜ ∩ A).card = 0 ↔ A ⊆ R := by
    rw [show Rᶜ ∩ A = A \ R by ext; simp [and_comm],card_eq_zero,sdiff_eq_empty_iff_subset]
  constructor
  · intro h
    have hh : (Rᶜ ∩ A).card = 0 := by simpa [splitRegion,oneZero,A] using h 1
    have hl : (R ∩ A).card = 1 := by simpa [splitRegion,oneZero,A] using h 0
    rw [inter_eq_right.mpr (he.mp hh)] at hl
    exact ⟨hl,he.mp hh⟩
  · rintro ⟨hc,hs⟩ i
    fin_cases i
    · simpa [splitRegion,oneZero,inter_eq_right.mpr hs] using hc
    · simpa [splitRegion,oneZero,A] using he.mpr hs

def locationBern (d : ℕ → ℝ) (n : ℕ) (R : Finset (Point n)) :=
  oneIn (bernWeight univ (d n/n)) R / regionMass (univ : Finset (Point n)) (d n/n) 1

def locationFixed (d : ℕ → ℝ) (n : ℕ) (R : Finset (Point n)) :=
  oneIn (fixedWeight (Point n) (sample d n)) R / fixedCounts n (sample d n) 1

theorem one_location (hd : ∀ᶠ n in atTop, 0 ≤ d n)
    (hv : Tendsto (fun n => windowCoord n (d n)) atTop (𝓝 v))
    (R : ∀ n, Finset (Point n))
    (hm : Tendsto (fun n => regionMean (R n) (d n/n)) atTop (𝓝 μ)) :
    Tendsto (fun n => locationBern d n (R n)) atTop
      (𝓝 (μ / (edgeK criticalC * Real.exp (-v)))) ∧
    Tendsto (fun n => locationFixed d n (R n)) atTop
      (𝓝 (μ / (edgeK criticalC * Real.exp (-v)))) := by
  let L := edgeK criticalC * Real.exp (-v)
  let a := fun i : Fin 2 => if i = 0 then μ else L-μ
  have hp : 0 < L := mul_pos (edgeK_pos critical_pos) (Real.exp_pos _)
  have hs : ∀ᶠ n in atTop, Pairwise fun i j => Disjoint (splitRegion (R n) i) (splitRegion (R n) j) := by
    refine Eventually.of_forall fun n i j hij => ?_
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | simp [splitRegion,disjoint_left]
  have ha (i : Fin 2) : Tendsto (fun n => regionMean (splitRegion (R n) i) (d n/n))
      atTop (𝓝 (a i)) := by
    by_cases h : i = 0
    · simpa only [splitRegion,h,if_true,a] using hm
    · simp only [splitRegion,if_neg h,a]
      exact ((critical_mean hd hv).sub hm).congr' (Eventually.of_forall fun n =>
        (difference_mean (subset_univ (R n)) _).symm)
  obtain ⟨h₁,h₂⟩ := joint_regions hd hv (fun n => splitRegion (R n)) a hs ha oneZero
  have hn : poissonMass L 1 ≠ 0 := by unfold poissonMass; positivity
  have he : (∏ i, poissonMass (a i) (oneZero i)) / poissonMass L 1 = μ/L := by
    simp [Fin.prod_univ_two,oneZero,a,poissonMass]
    rw [mul_right_comm,← Real.exp_add,show -μ + (μ-L) = -L by ring]
    exact mul_div_mul_left _ _ (Real.exp_pos _).ne'
  rw [← show L = edgeK criticalC * Real.exp (-v) from rfl,← he]
  exact ⟨h₁.div (critical_poisson hd hv 1) hn,h₂.div (fixed_critical_poisson hd hv 1) hn⟩

theorem single_normal (hd : ∀ᶠ n in atTop, 0 ≤ d n)
    (hv : Tendsto (fun n => windowCoord n (d n)) atTop (𝓝 v)) {T : ℝ} (ht : 0 ≤ T) :
    Tendsto (fun n => locationBern d n (boundaryBand n T)ᶜ) atTop (𝓝 (Real.exp (-T))) ∧
    Tendsto (fun n => locationFixed d n (boundaryBand n T)ᶜ) atTop (𝓝 (Real.exp (-T))) := by
  have h := one_location hd hv (fun n => (boundaryBand n T)ᶜ) (normal_tail hd hv ht).1
  rw [mul_div_cancel_left₀ _ (mul_pos (edgeK_pos critical_pos) (Real.exp_pos _)).ne'] at h
  exact h

end
end Conditioning.Square
