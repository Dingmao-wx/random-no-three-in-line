import SparseRegion

/-! A finite conditional total-variation estimate at size floor(d n).
All expectations in the price use the independent law. -/
namespace Conditioning.Bridges
open Finset Real Decouple Stein Slices Square RandomGrid
noncomputable section
open scoped Classical
variable {n K m : ℕ} {p : ℝ}
variable {c C d a b : ℝ} {U : Regions n} {R : Finset (Point n)}
variable {f : ℕ → List ℕ → ℝ}

def fixedTV (d : ℝ) (U : Regions n) :=
  sliceTV ⌊d*n⌋₊ M (countsIn U) (fun D => poissonProduct (d/n) U (Stein.event D))

def fixedBound (U : Regions n) (K B k : ℕ) (width : Finset (Point n) → ℕ) (c C d a b : ℝ) :=
  min (sparseCost U (d/n) c C)
    (sumPrice (⌊d*n⌋₊-1) K B k (d/n) a b width (active U))

theorem fixed_optimum (hn : 0 < n) (hk : 0 < K) (hnk : K ≤ n) (hc : 0 < c)
    (hd : c ≤ d) (hC : d ≤ C) (hu : d/n ≤ 1/2) (hl : 1 < liftFloor K c C)
    (ht : 16384 ≤ d*n) (hs : U.Pairwise Disjoint) (ha : 0 < a) (hb : 0 < b)
    {B : ℕ} (hB : 0 < B) (k : ℕ) (width : Finset (Point n) → ℕ)
    (hw : ∀ S, 0 < width S ∧ width S ≤ B^k) :
    fixedTV d U ≤ fixedBound U K B k width c C d a b := by
  have hdn := hc.trans_le hd
  have he : (n:ℝ)^2 * (d/n) = d*n := by field_simp; ring
  have ht' : 16384 ≤ (n:ℝ)^2 * (d/n) := by rwa [he]
  have hm : 1 ≤ ⌊d*n⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hj : ⌊d*n⌋₊-1+1 = ⌊(n:ℝ)^2 * (d/n)⌋₊ := by rw [he,Nat.sub_add_cancel hm]
  have hv := (grid_pair (by positivity) hu ht' hj).2
  rw [Nat.sub_add_cancel hm] at hv
  unfold fixedTV
  apply slice_conditional (Q := poissonProduct (d/n) U)
  intro g hg
  have hh := grid_product hn hk hnk hc hd hC hu hl ht' hj hs ha hb hB k width hw hg
  rw [Nat.sub_add_cancel hm] at hh
  exact le_min (sparse_product hn hc hd hC hu hs hv hg) hh

end
end Conditioning.Bridges
