import GridHead

/-! The comparison telescopes over suffixes. Each region has its own width. -/
namespace Conditioning.Bridges
open Finset Real Decouple Stein Slices Square RandomGrid
noncomputable section
open scoped Classical
variable {n K m : ℕ} {p : ℝ}
variable {c C d a b : ℝ} {U : Regions n} {R : Finset (Point n)}
variable {f : ℕ → List ℕ → ℝ}

def active (U : Regions n) := U.filter (fun R => decide (R ≠ ∅))

def inflate : Regions n → List ℕ → List ℕ
  | [], _ => []
  | R::T, x => if R = ∅ then 0 :: inflate T x else x.headD 0 :: inflate T x.tail

theorem active_counts (U : Regions n) (s : Finset (Point n)) :
    inflate U (countsIn (active U) s) = countsIn U s := by
  induction U with
  | nil => rfl
  | cons R T ih =>
    by_cases he : R = ∅
    · subst R
      simpa only [inflate,active,countsIn,List.filter_cons,List.map_cons,number,
        empty_inter,card_empty,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,
        if_false,if_true,List.cons.injEq,true_and] using ih
    simp [active,countsIn] at ih
    simp [active,inflate,countsIn,he,ih]

theorem active_product (U : Regions n) (p : ℝ) (g : List ℕ → ℝ) :
    poissonProduct p (active U) (fun v => g (inflate U v)) = poissonProduct p U g := by
  induction U generalizing g with
  | nil => rfl
  | cons R T ih =>
    by_cases he : R = ∅
    · subst R
      have hz : regionMean (∅ : Finset (Point n)) p = 0 := by simp [region_mean]
      have hh := ih (fun t => g (0::t))
      simpa [active,inflate,poissonProduct,hz,mean_zero] using hh
    have hh := ih (fun t => Stein.mean (regionMean R p) (fun j => g (j::t)))
    simpa [active,inflate,poissonProduct,he] using hh

def sumPrice (m K B k : ℕ) (p a b : ℝ) (width : Finset (Point n) → ℕ) : Regions n → ℝ
  | [] => 0
  | R::T => headPrice R T m K (width R) B k p a b + sumPrice m K B k p a b width T

def sliceGap (p : ℝ) (size : ℕ) (U : Regions n) (f : ℕ → List ℕ → ℝ) :=
  slice univ size (fun s => f (M s) (countsIn U s)) -
    slice (univ : Finset (Point n)) size (fun s => poissonProduct p U (f (M s)))

theorem positive_product (hn : 0 < n) (hk : 0 < K) (hnk : K ≤ n) (hc : 0 < c)
    (hd : c ≤ d) (hC : d ≤ C) (hu : d/n ≤ 1/2) (hl : 1 < liftFloor K c C)
    (ht : 16384 ≤ (n:ℝ)^2 * (d/n)) (hm : m+1 = ⌊(n:ℝ)^2 * (d/n)⌋₊)
    (hs : U.Pairwise Disjoint) (hU : ∀ S ∈ U, S.Nonempty)
    (ha : 0 < a) (hb : 0 < b)
    {B : ℕ} (hB : 0 < B) (k : ℕ) (width : Finset (Point n) → ℕ)
    (hw : ∀ S, 0 < width S ∧ width S ≤ B^k)
    (hf : ∀ i t, |f i t| ≤ 1) :
    |sliceGap (d/n) (m+1) U f| ≤ sumPrice m K B k (d/n) a b width U := by
  induction U generalizing f with
  | nil => simp [sumPrice,sliceGap,countsIn,poissonProduct]
  | cons R T ih =>
    let g := fun i t => Stein.mean (regionMean R (d/n)) (fun j => f i (j::t))
    have hdn := hc.trans_le hd
    have hp := region_positive (hU R (by simp)) (show 0 < d/n by positivity) hu
    have hg : ∀ i t, |g i t| ≤ 1 := fun _ _ => mean_le hp (fun _ => hf _ _)
    have hh := replace_head hn hk hnk hc hd hC hu hl ht hm hs hU ha hb
      (hw R).1 hB k (hw R).2 hf
    have htail := ih (List.pairwise_cons.mp hs).2 (fun S hS => hU S (List.mem_cons_of_mem R hS)) hg
    rw [sliceGap,sumPrice]
    exact (abs_sub_le _ (slice univ (m+1) (fun s => g (M s) (countsIn T s))) _).trans
      (add_le_add hh htail)

theorem grid_product (hn : 0 < n) (hk : 0 < K) (hnk : K ≤ n) (hc : 0 < c)
    (hd : c ≤ d) (hC : d ≤ C) (hu : d/n ≤ 1/2) (hl : 1 < liftFloor K c C)
    (ht : 16384 ≤ (n:ℝ)^2 * (d/n)) (hm : m+1 = ⌊(n:ℝ)^2 * (d/n)⌋₊)
    (hs : U.Pairwise Disjoint) (ha : 0 < a) (hb : 0 < b)
    {B : ℕ} (hB : 0 < B) (k : ℕ) (width : Finset (Point n) → ℕ)
    (hw : ∀ S, 0 < width S ∧ width S ≤ B^k) (hf : ∀ i t, |f i t| ≤ 1) :
    |sliceGap (d/n) (m+1) U f| ≤ sumPrice m K B k (d/n) a b width (active U) := by
  have hh : (active U).Pairwise Disjoint := hs.filter _
  have hn' : ∀ S ∈ active U, S.Nonempty := fun S hS =>
    nonempty_iff_ne_empty.mpr (of_decide_eq_true (List.mem_filter.mp hS).2)
  have hg := positive_product hn hk hnk hc hd hC hu hl ht hm hh hn' ha hb hB k width hw
    (f := fun i t => f i (inflate U t)) (fun _ _ => hf _ _)
  simpa only [sliceGap,active_counts,active_product] using hg

end
end Conditioning.Bridges
