import FieldIndependence
import FixedPattern

/-! Joint point probabilities for any fixed finite family of disjoint regions. -/
namespace Conditioning.Square
open Finset Real Filter Topology RandomGrid Slices
noncomputable section
open scoped Classical
variable {n : ℕ} {d : ℕ → ℝ} {v c : ℝ}
open Arrival RandomGrid.Scan Decouple
open Pattern
variable {ι : Type*} [Fintype ι] [DecidableEq ι]


def regionTest (R : ι → Finset (Point n)) (k : ι → ℕ) (S : Finset (Point n)) :=
  ∏ i, Pattern.hits (R i) (k i) S

def jointRegionMass (w : Finset (Point n) → ℝ) (R : ι → Finset (Point n)) (k : ι → ℕ) :=
  evaluate w (iso (triples n)) (regionTest R k)

omit [DecidableEq ι] in
theorem test_indicator (R : ι → Finset (Point n)) (k : ι → ℕ) (S : Finset (Point n)) :
    regionTest R k S = if ∀ i, (R i ∩ S).card = k i then 1 else 0 := by
  split
  · rename_i h
    simp [regionTest,Pattern.hits,h]
  · rename_i h
    push_neg at h
    obtain ⟨i,hi⟩ := h
    exact prod_eq_zero (mem_univ i) (by simp [Pattern.hits,hi])

omit [DecidableEq ι] in
theorem joint_region_formula (w : Finset (Point n) → ℝ) (R : ι → Finset (Point n)) (k : ι → ℕ) :
    jointRegionMass w R k = ∑ s ∈ (univ : Finset (Point n)).powerset.filter
      (fun s => ∀ i, (R i ∩ iso (triples n) s).card = k i), w s := by
  rw [jointRegionMass,evaluate,sum_filter]
  simp only [test_indicator,mul_ite,mul_one,mul_zero]

theorem field_region {μ : ℝ} (hd : ∀ᶠ n in atTop, 0 ≤ d n)
    (hv : Tendsto (fun n => windowCoord n (d n)) atTop (𝓝 v))
    (R : ∀ n, Finset (Point n))
    (hm : Tendsto (fun n => regionMean (R n) (d n/n)) atTop (𝓝 μ)) (k : ℕ) :
    Tendsto (fun n => evaluate (fieldWeight (siteProb (d n/n))) id (Pattern.hits (R n) k))
      atTop (𝓝 (poissonMass μ k)) := by
  have hb := window_compact hd hv
  have ht := independent_test_limit (half_pos critical_pos) hb (critical_mean hd hv)
    (fun n => Pattern.hits (R n) k) (by intros; simp only [Pattern.hits]; split <;> norm_num)
  have hl := regional_poisson (half_pos critical_pos) hb R hm k
  have he (n : ℕ) : evaluate (bernWeight univ (d n/n)) (iso (triples n)) (Pattern.hits (R n) k) =
      regionMass (R n) (d n/n) k := by
    simp only [evaluate,Pattern.hits,regionMass,sum_filter,mul_ite,mul_one,mul_zero]
  simp_rw [he] at ht
  simpa only [sub_sub_cancel,sub_zero] using hl.sub ht

theorem joint_regions (hd : ∀ᶠ n in atTop, 0 ≤ d n)
    (hv : Tendsto (fun n => windowCoord n (d n)) atTop (𝓝 v))
    (R : ∀ n, ι → Finset (Point n)) (μ : ι → ℝ)
    (hR : ∀ᶠ n in atTop, Pairwise fun i j => Disjoint (R n i) (R n j))
    (hm : ∀ i, Tendsto (fun n => regionMean (R n i) (d n/n)) atTop (𝓝 (μ i)))
    (k : ι → ℕ) :
    Tendsto (fun n => jointRegionMass (bernWeight univ (d n/n)) (R n) k) atTop
      (𝓝 (∏ i, poissonMass (μ i) (k i))) ∧
    Tendsto (fun n => jointRegionMass (fixedWeight (Point n) (sample d n)) (R n) k) atTop
      (𝓝 (∏ i, poissonMass (μ i) (k i))) := by
  have hg (n : ℕ) (S : Finset (Point n)) : |regionTest (R n) k S| ≤ 1 := by
    rw [test_indicator]; split <;> norm_num
  have hf : Tendsto (fun n => evaluate (fieldWeight (siteProb (d n/n))) id (regionTest (R n) k))
      atTop (𝓝 (∏ i, poissonMass (μ i) (k i))) := by
    have h := tendsto_finset_prod univ (fun i _ =>
      field_region hd hv (fun n => R n i) (hm i) (k i))
    exact h.congr' (hR.mono fun n hn => (Pattern.independent_counts _ (R n) k hn univ).symm)
  have he := independent_test_limit (half_pos critical_pos) (window_compact hd hv)
    (critical_mean hd hv) (fun n => regionTest (R n) k) hg
  have hb := he.add hf
  simp only [sub_add_cancel,zero_add] at hb
  refine ⟨hb,?_⟩
  have ht := (transfer_test hd hv (fun n => regionTest (R n) k) hg).add hb
  simpa only [sub_add_cancel,zero_add,jointRegionMass] using ht

end
end Conditioning.Square
