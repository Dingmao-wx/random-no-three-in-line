import SliceEvents

/-! When counts are scarce the whole vector can be compared with zero.
Only isolates in the union of the regions enter the cost. -/
namespace Conditioning.Bridges
open Finset Real Decouple Stein Slices Square RandomGrid
noncomputable section
open scoped Classical
variable {n K m : ℕ} {p : ℝ}
variable {c C d a b : ℝ} {U : Regions n} {R : Finset (Point n)}
variable {f : ℕ → List ℕ → ℝ}

def zeroList (U : Regions n) := U.map (fun _ => (0:ℕ))

theorem zero_test (U : Regions n) (s : Finset (Point n)) {g : List ℕ → ℝ}
    (hg : ∀ t, |g t| ≤ 1) :
    |g (countsIn U s) - g (zeroList U)| ≤ 2 * (freeWeight (triples n) (covered U)).incoming s := by
  rw [free_in]
  by_cases hz : number (triples n) (covered U) s = 0
  · have he : countsIn U s = zeroList U := by
      apply List.map_congr_left
      intro R hr
      have h : R ⊆ covered U := fun x hx => covered_iff.mpr ⟨R,hr,hx⟩
      have hh : number (triples n) R s ≤ number (triples n) (covered U) s :=
        card_le_card (show R ∩ iso (triples n) s ⊆ covered U ∩ iso (triples n) s from
          fun _ hx => mem_inter.mpr ⟨h (mem_inter.mp hx).1,(mem_inter.mp hx).2⟩)
      exact Nat.eq_zero_of_le_zero (hh.trans_eq hz)
    rw [he,sub_self,abs_zero,hz,Nat.cast_zero,mul_zero]
  have hh : (1:ℝ) ≤ number (triples n) (covered U) s := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
  exact (abs_sub ..).trans ((add_le_add (hg _) (hg _)).trans (by linarith))

theorem product_zero (hn : 0 < n) (hc : 0 < c) (hd : c ≤ d) (hC : d ≤ C)
    (hu : d/n ≤ 1/2) (hs : U.Pairwise Disjoint)
    {g : List ℕ → ℝ} (hg : ∀ t, |g t| ≤ 1) :
    |g (zeroList U) - poissonProduct (d/n) U g| ≤
      2 * regionMean (covered U) (d/n) + U.length * steinRate n c C := by
  have hv := core_vector hn hc hd hC hu hs (h := fun _ => g) (fun _ => hg)
  simp only [vectorGap,avg_const] at hv
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ hv)
  have hdn := hc.trans_le hd
  have hp : 0 ≤ d/n := by positivity
  have hq : d/n ≤ 1 := by linarith
  let w := freeWeight (triples n) (covered U)
  have he : avg (d/n) univ (fun s => 2 * w.incoming s) = 2 * regionMean (covered U) (d/n) := by
    rw [← free_total,← Score.incoming_mean]
    simp only [avg,w,mul_sum,mul_left_comm (2:ℝ)]
  rw [abs_sub_comm,← avg_const (d/n) (g (zeroList U)) (univ : Finset (Point n)),avg_sub,← he]
  exact (avg_abs hp hq _).trans (avg_mono hp hq fun s _ => zero_test U s hg)

def sparseCost (U : Regions n) (p c C : ℝ) :=
  4098 * regionMean (covered U) p + U.length * steinRate n c C

theorem sparse_product (hn : 0 < n) (hc : 0 < c) (hd : c ≤ d) (hC : d ≤ C)
    (hu : d/n ≤ 1/2) (hs : U.Pairwise Disjoint)
    (h : Central (Point n) (d/n) m) (hf : ∀ i t, |f i t| ≤ 1) :
    |sliceGap (d/n) m U f| ≤ sparseCost U (d/n) c C := by
  let w := freeWeight (triples n) (covered U)
  let a := 2 * regionMean (covered U) (d/n) + U.length * steinRate n c C
  have hh := incoming_slice w h
  have hb (s : Finset (Point n)) :
      |f (M s) (countsIn U s) - poissonProduct (d/n) U (f (M s))| ≤ 2*w.incoming s + a :=
    (abs_sub_le _ (f (M s) (zeroList U)) _).trans (add_le_add
      (zero_test U s (hf _)) (product_zero hn hc hd hC hu hs (hf _)))
  rw [sliceGap,← level_sub]
  refine (level_abs ..).trans ((level_mono (fun s _ => hb s)).trans ?_)
  rw [level_add,level_scale,slice_const _ (by simpa using h.valid)]
  unfold w at *
  rw [free_total] at hh
  unfold sparseCost a
  linarith only [hh]

end
end Conditioning.Bridges
