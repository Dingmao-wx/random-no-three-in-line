import GridReplacement

/-! Replacing just the first region in an arbitrary disjoint list. -/
namespace Conditioning.Bridges
open Finset Real Decouple Stein Slices Square RandomGrid
noncomputable section
open scoped Classical
variable {n K m : ℕ} {p : ℝ}
variable {c C d a b : ℝ} {U : Regions n} {R : Finset (Point n)}
variable {f : ℕ → List ℕ → ℝ}

def readList {l : ℕ} (x : Option (Fin l) → ℕ) :=
  List.ofFn (fun i => x (some i))

theorem read_counts (U : Regions n) (s : Finset (Point n)) :
    readList (observe (triples n) M (tally U.get) s) = countsIn U s := by
  have he := List.map_ofFn U.get (fun R => number (triples n) R s)
  rw [List.ofFn_get] at he
  exact he.symm

theorem indexed_separate (hs : U.Pairwise Disjoint) : Separate U.get := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with h|h
  · exact List.pairwise_iff_get.mp hs i j h
  exact (List.pairwise_iff_get.mp hs j i h).symm

def listTest (l : ℕ) (f : ℕ → List ℕ → ℝ) (x : Option (Fin l) → ℕ) :=
  f (x none) (readList x)

theorem head_update (R : Finset (Point n)) (U : Regions n) (s : Finset (Point n))
    (j : ℕ) (f : ℕ → List ℕ → ℝ) :
    let x := observe (triples n) M (tally (R::U).get) s
    listTest (R::U).length f ((axis (some (0 : Fin (U.length+1)))).set x j) =
      f (M s) (j :: countsIn U s) := by
  have he := read_counts U s
  change f (M s) (List.ofFn (n := U.length+1) _) = _
  rw [List.ofFn_succ]
  rw [← he]
  congr 2

def headPrice (R : Finset (Point n)) (U : Regions n) (m K width B k : ℕ) (p a b : ℝ) :=
  price (triples n) M (longScore (K^2) n) (R::U).get (List.finRange (R::U).length)
    m (K^2) width B k p (rowBound n) a b (regionMean R p)

set_option maxHeartbeats 600000 in
theorem replace_head (hn : 0 < n) (hk : 0 < K) (hnk : K ≤ n) (hc : 0 < c)
    (hd : c ≤ d) (hC : d ≤ C) (hu : d/n ≤ 1/2) (hl : 1 < liftFloor K c C)
    (ht : 16384 ≤ (n:ℝ)^2 * (d/n)) (hm : m+1 = ⌊(n:ℝ)^2 * (d/n)⌋₊)
    (hs : (R::U).Pairwise Disjoint) (hU : ∀ S ∈ R::U, S.Nonempty)
    (ha : 0 < a) (hb : 0 < b)
    {width B : ℕ} (hw : 0 < width) (hB : 0 < B) (k : ℕ) (hwidth : width ≤ B^k)
    (hf : ∀ i t, |f i t| ≤ 1) :
    |slice univ (m+1) (fun s => f (M s) (countsIn (R::U) s)) -
      slice univ (m+1) (fun s => Stein.mean (regionMean R (d/n))
        (fun j => f (M s) (j :: countsIn U s)))| ≤
      headPrice R U m K width B k (d/n) a b := by
  have hh := grid_replace hn hk hnk hc hd hC hu hl ht hm (R::U).get (indexed_separate hs)
    (fun i => hU _ (List.get_mem _ i)) _ List.mem_finRange ha hb hw hB k hwidth
    (0 : Fin (U.length+1)) (f := listTest (R::U).length f) (fun _ => hf _ _)
  have h₁ (s) : listTest (R::U).length f (observe (triples n) M (tally (R::U).get) s) =
      f (M s) (countsIn (R::U) s) := by rw [listTest,read_counts]; rfl
  simpa only [sample,law,LinearMap.coe_mk,AddHom.coe_mk,h₁,replaceAt,head_update,
    List.get_cons_zero,headPrice] using hh

end
end Conditioning.Bridges
