import RegionReplacement
import GridDetection
import ShortComparison

/-! Finite square-grid comparison. In this file m is one less than the sample size. -/
namespace Conditioning.Bridges
open Finset Real Decouple Stein Slices Square RandomGrid
noncomputable section
open scoped Classical
variable {n K m : ℕ} {p : ℝ}
variable {ι : Type*} [DecidableEq ι] {c C d a b : ℝ}

theorem free_total (U : Finset (Point n)) (p : ℝ) :
    (freeWeight (triples n) U).total p = regionMean U p := by
  rw [← Score.incoming_mean,← number_mean]
  exact avg_congr p fun s _ => free_in (triples n) U s

theorem free_spread (U : Finset (Point n)) (p : ℝ) :
    (freeWeight (triples n) U).spread p = potentialVar U p := by
  have hh (s : Finset (Point n)) : (freeWeight (triples n) U).out p s =
      potential (triples n) U p s := by
    rw [Score.out,potential,← show univ.filter (fun x => x ∈ U) = U by ext; simp]
    rw [sum_filter]
    apply sum_congr rfl
    intro x _
    by_cases hx : x ∈ U <;> simp [Score.mass,freeWeight,eligible,hx]
  rw [Score.spread,free_total,potentialVar]
  exact avg_congr p fun s _ => by rw [hh,sub_sq_comm]

theorem grid_center (n : ℕ) (p : ℝ) :
    center (Point n) p = (n:ℝ)^2 * p := by
  simp [center,Point,Fintype.card_prod,pow_two]

theorem grid_pair (hp : 0 ≤ p) (hu : p ≤ 1/2)
    (hn : 16384 ≤ (n:ℝ)^2 * p)
    (hm : m+1 = ⌊(n:ℝ)^2 * p⌋₊) :
    Central (Point n) p m ∧ Central (Point n) p (m+1) := by
  rw [← grid_center] at hn hm
  have h₁ : ((m+1:ℕ):ℝ) ≤ center (Point n) p := by
    rw [hm]
    exact Nat.floor_le (by linarith)
  have h₂ := Nat.lt_floor_add_one (center (Point n) p)
  rw [← hm] at h₂
  have h₃ : m+1 ≤ Fintype.card (Point n) := by
    exact_mod_cast h₁.trans (show center (Point n) p ≤ (Fintype.card (Point n):ℝ) from
      mul_le_of_le_one_right (by positivity) (by linarith))
  push_cast at h₁ h₂
  exact ⟨⟨hp,hu,hn,by linarith,by linarith,by omega⟩,
    ⟨hp,hu,hn,by push_cast; linarith,by push_cast; linarith,h₃⟩⟩

theorem grid_gap (hn : 0 < n) (hk : 0 < K) (hnk : K ≤ n) (hc : 0 < c)
    (hd : c ≤ d) (hC : d ≤ C) (hu : d/n ≤ 1/2) (hl : 1 < liftFloor K c C) :
    0 < gap (triples n) (longScore (K^2) n) (d/n) := by
  have hdn : 0 < d := hc.trans_le hd
  have hz : (univ : Finset (Point n)).Nonempty :=
    ⟨(⟨0,hn⟩,⟨0,hn⟩),mem_univ _⟩
  have hm := region_positive hz (show 0 < d/n by positivity) hu
  rw [gap,free_total,sub_pos]
  exact (lt_mul_of_one_lt_right hm hl).trans_le (total_lift K hk hnk hc hd hC hu)

theorem grid_replace (hn : 0 < n) (hk : 0 < K) (hnk : K ≤ n) (hc : 0 < c)
    (hd : c ≤ d) (hC : d ≤ C) (hu : d/n ≤ 1/2) (hl : 1 < liftFloor K c C)
    (ht : 16384 ≤ (n:ℝ)^2 * (d/n)) (hm : m+1 = ⌊(n:ℝ)^2 * (d/n)⌋₊)
    (U : ι → Finset (Point n)) (hs : Separate U) (hU : ∀ i, (U i).Nonempty)
    (l : List ι) (hi : ∀ i, i ∈ l) (ha : 0 < a) (hb : 0 < b)
    {width B : ℕ} (hw : 0 < width) (hB : 0 < B) (k : ℕ) (hwidth : width ≤ B^k)
    (i : ι) {f : (Option ι → ℕ) → ℝ} (hf : Bounded f 1) :
    let ν := regionMean (U i) (d/n)
    let P := sample (triples n) M U (m+1)
    |P f - P (replaceAt (axis (some i)) ν f)| ≤
      price (triples n) M (longScore (K^2) n) U l m (K^2) width B k (d/n) (rowBound n) a b ν := by
  have hdn : 0 < d := hc.trans_le hd
  have hp : 0 < d/n := by positivity
  obtain ⟨h,h'⟩ := grid_pair hp.le hu ht hm
  have hμ (j : ι) : 0 < (freeWeight (triples n) (U j)).total (d/n) := by
    rw [free_total]
    exact region_positive (hU j) hp hu
  have hh := replace_region (triples n) M (longScore (K^2) n) U l (grid_rank n)
    grid_singleton (grid_extends (K^2) n) (shortLinks (K^2) n (by positivity))
    (grid_detect n (by positivity)) (gridLinks n) (grid_all n) grid_row hs hi h h'
    (grid_gap hn hk hnk hc hd hC hu hl) ha hb hμ hw hB k hwidth i hf
  simp only [free_total] at hh
  exact hh

end
end Conditioning.Bridges
