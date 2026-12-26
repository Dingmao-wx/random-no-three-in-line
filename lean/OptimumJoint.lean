import ResidualMoves
import OptimumSmoothing

/-! The joint optimum criterion. Only the scalar residual needs a shift estimate. -/
namespace Conditioning.Square
open Finset Real Filter Topology RandomGrid RandomGrid.Scan Decouple Stein
noncomputable section
open scoped Classical
variable {n : ℕ} {p c C d μ : ℝ} {x y : Point n}

def covered : Regions n → Finset (Point n)
  | [] => ∅
  | R::U => R ∪ covered U

theorem covered_iff {U : Regions n} :
    x ∈ covered U ↔ ∃ B ∈ U, x ∈ B := by
  induction U with
  | nil => simp [covered]
  | cons R U ih => simp [covered,ih]

theorem counts_sum {U : Regions n} (hs : U.Pairwise Disjoint) (s : Finset (Point n)) :
    (countsIn U s).sum = number (triples n) (covered U) s := by
  induction U with
  | nil => simp [countsIn,number,covered]
  | cons R U ih =>
    obtain ⟨hr,ht⟩ := List.pairwise_cons.mp hs
    have h : Disjoint R (covered U) := by
      refine disjoint_left.mpr fun x hx hy => ?_
      obtain ⟨B,hB,hxB⟩ := covered_iff.mp hy
      exact disjoint_left.mp (hr B hB) hx hxB
    change number (triples n) R s + (countsIn U s).sum = _
    rw [ih ht,number,number,number,covered,union_inter_distrib_right,
      card_union_of_disjoint ((h.mono_left inter_subset_left).mono_right inter_subset_left)]

theorem product_unit (hp : 0 < p) (hu : p ≤ 1/2) (U : Regions n)
    (h : List ℕ → ℝ) (hh : ∀ t, |h t| ≤ 1) : |poissonProduct p U h| ≤ 1 := by
  induction U generalizing h with
  | nil => exact hh []
  | cons R U ih =>
    have hm : 0 ≤ regionMean R p := by
      rw [region_mean]
      exact sum_nonneg fun _ _ => (siteProb_pos _ hp hu).le
    exact ih _ (fun _ => mean_unit hm (fun _ => hh _))

theorem residual_comparison (hn : 0 < n) (hc : 0 < c) (hd : c ≤ d) (hC : d ≤ C)
    (hu : d/n ≤ 1/2) {U : Regions n} (hs : U.Pairwise Disjoint) :
    Comparison (d/n) residual (countsIn U) (poissonProduct (d/n) U)
      (U.length * steinRate n c C) :=
  fun _ hh => vector_stein hn hc hd hC hu hs (fun _ _ => residual_invariant _) hh

def countOffset (n : ℕ) (p : ℝ) (j : ℕ) :=
  avg p (univ : Finset (Point n)) fun s => |((iso (triples n) s).card:ℝ) - j|

theorem offset_bound (hp : 0 ≤ p) (hu : p ≤ 1) (j : ℕ) :
    countOffset n p j ≤ √(regionVariance (univ : Finset (Point n)) p) +
      |regionMean (univ : Finset (Point n)) p - j| := by
  let V := (univ : Finset (Point n))
  let f := fun s => ((iso (triples n) s).card:ℝ) - regionMean V p
  have he : regionVariance V p = avg p univ (fun s => (f s)^2) := by
    simp only [V,regionVariance,univ_inter,avg,f]
    exact sum_congr rfl fun _ _ => mul_comm ..
  have ha := avg_linear p V 1 1 (fun s => |f s|) (fun _ => |regionMean V p - j|)
  simp only [one_mul,avg_const] at ha
  rw [he]
  refine le_trans ?_ (add_le_add (avg_rms hp hu f) le_rfl)
  rw [← ha]
  exact avg_mono hp hu fun s _ => abs_sub_le _ _ _

theorem joint_optimum_bound (hn : 0 < n) (hc : 0 < c) (hd : c ≤ d) (hC : d ≤ C)
    (hu : d/n ≤ 1/2) {U : Regions n} (hs : U.Pairwise Disjoint) (hf : covered U = univ)
    {a b : ℝ} (ht : Translation (d/n) (residual (n := n)) a b) (j : ℕ)
    {h : ℕ → List ℕ → ℝ} (hh : ∀ i t, |h i t| ≤ 1) :
    |vectorGap (d/n) U M h| ≤ 5*(U.length * steinRate n c C) +
      2*(a * countOffset n (d/n) j + b) := by
  have hp := hc.trans_le hd
  have hq : 0 < d/n := by positivity
  have he (s : Finset (Point n)) : (countsIn U s).sum = (iso (triples n) s).card := by
    rw [counts_sum hs,hf,number,univ_inter]
  have hm (s : Finset (Point n)) : residual s + (countsIn U s).sum = M s := by
    rw [counts_sum hs,hf, optimum_sum]
  have hx := transfer_sum hq.le (by linarith) (residual_comparison hn hc hd hC hu hs)
    ht List.sum j (product_unit hq hu U) h hh
  simp only [hm] at hx
  simp only [he] at hx
  exact hx

theorem joint_optimum_flow (hn : 0 < n) (hc : 0 < c) (hd : c ≤ d) (hC : d ≤ C)
    (hu : d/n ≤ 1/2) {U : Regions n} (hs : U.Pairwise Disjoint) (hf : covered U = univ)
    (q : Flow (Point n)) (hq : ∀ s t, 0 ≤ q s t)
    {h : ℕ → List ℕ → ℝ} (hh : ∀ i t, |h i t| ≤ 1) :
    |vectorGap (d/n) U M h| ≤ 5*(U.length * steinRate n c C) +
      2*(imbalance (d/n) q * (√(regionVariance (univ : Finset (Point n)) (d/n))+1)
        + 2 * displacement residual q) := by
  let V := (univ : Finset (Point n))
  let u := regionMean V (d/n)
  have hp := hc.trans_le hd
  have ht : 0 < d/n := by positivity
  have hm : 0 ≤ u := by
    unfold u
    rw [region_mean]
    exact sum_nonneg fun _ _ => (siteProb_pos _ ht hu).le
  have ha : |u - ↑⌊u⌋₊| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le hm))]
    linarith [Nat.lt_floor_add_one u]
  refine (joint_optimum_bound hn hc hd hC hu hs hf (flow_translation _ _ q hq) ⌊u⌋₊ hh).trans ?_
  have hb : 0 ≤ imbalance (d/n) q :=
    sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left ((offset_bound ht.le (by linarith) ⌊u⌋₊).trans
      (add_le_add le_rfl ha)) hb) le_rfl) (by norm_num))

end
end Conditioning.Square
