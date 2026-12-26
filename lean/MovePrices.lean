import RegionView

/-! Explicit finite coefficients from row bounds, Bernoulli statistics and two cutoffs. -/
namespace Conditioning.Bridges
open Finset Real Stein Slices Decouple
noncomputable section
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
variable [Fintype α] {m K J : ℕ} {p R d t : ℝ}
variable (H : Finset (Finset α)) (r : Finset α → ℕ) (w : Score α)
variable (U : ι → Finset α) (l : List ι)

def endpointPrice (m : ℕ) (p : ℝ) :=
  max 0 (linkCost w (freeWeight H univ) m p / gap H w p)

def rankPrice (K m : ℕ) (p d : ℝ) :=
  let a := 1024 * avg p univ (height r)
  max 0 (max (rate α m * cost w K p d a / gap H w p) (a/((m:ℝ)+1)))

def isolatePrice (K m : ℕ) (p R t : ℝ) :=
  max 0 (max (rate α m * cost w K p t (2048 * (freeWeight H univ).total p) / gap H w p)
    (ordinaryCount H m p R / ((m:ℝ)+1)))

def regionPrice (m : ℕ) (p : ℝ) (C : Score α → ℕ → ℝ → ℝ) :=
  ∑ i ∈ l.toFinset, max 0 (C (freeWeight H (U i)) m p / (freeWeight H (U i)).total p)

theorem within {x y a b : ℝ} (hy : 0 < y) (h : x/y ≤ max a b) :
    x ≤ y * max a b := by rw [mul_comm]; exact (div_le_iff₀ hy).mp h

theorem region_price_nn (m : ℕ) (p : ℝ) (C : Score α → ℕ → ℝ → ℝ) :
    0 ≤ regionPrice H U l m p C := sum_nonneg fun _ _ => le_max_left ..

theorem region_price (C : Score α → ℕ → ℝ → ℝ) (i : ι) (hi : i ∈ l)
    (hp : 0 < (freeWeight H (U i)).total p) :
    C (freeWeight H (U i)) m p ≤ (freeWeight H (U i)).total p * regionPrice H U l m p C := by
  rw [mul_comm,← div_le_iff₀ hp]
  refine (le_max_right 0 _).trans ?_
  exact single_le_sum (f := fun j => max 0 (C (freeWeight H (U j)) m p /
    (freeWeight H (U j)).total p)) (fun _ _ => le_max_left ..) (List.mem_toFinset.mpr hi)

def families (hr : RankOf H r) (hs : Separate U) (hl : ∀ i, i ∈ l)
    (hp : ∀ i, 0 < (freeWeight H (U i)).total p) (m : ℕ) :
    ∀ j ∈ directions l, Channel (observe H r (tally U)) (axes (Option ι)) none j m p
      (regionPrice H U l m p sourceCost) (regionPrice H U l m p targetCost)
  | none, h => False.elim (by simp [directions] at h)
  | some i, _ => tallyChannel U H r hr hs i (hp i)
      (region_price H U l sourceCost i (hl i) (hp i))
      (region_price H U l targetCost i (hl i) (hp i))

def prices (hr : RankOf H r) (hl : ∀ x, Legal H {x})
    (he : ExtendsFree H w) (G : Links α K) (hg : Detects H G w)
    (G' : Links α J) (hg' : Detects H G' (white α)) (hR : ∀ y, row G' y ≤ R)
    (hs : Separate U) (hi : ∀ i, i ∈ l)
    (h : Central α p m) (h' : Central α p (m+1))
    (hp : 0 < gap H w p) (hd : 0 < d) (ht : 0 < t) :
    Moves (observe H r (tally U)) (axes (Option ι)) none (directions l) m p
      (endpointPrice H w m p) (rankPrice H r w K m p d) (isolatePrice H w K m p R t) := by
  have hm : (0:ℝ) < m+1 := by positivity
  exact certifiedMoves H r (tally U) w (tally_display U hs l hi) h h' (rank_mono H r hr)
    (rank_delete H r hr) he G hg (detect_certifies H r hr hl G w hg) G' hg' hR hp
    (within hp (le_max_right ..)) hd ht
    (within hp ((le_max_left ..).trans (le_max_right ..)))
    (within hp ((le_max_left ..).trans (le_max_right ..)))
    (within hm ((le_max_right ..).trans (le_max_right ..)))
    (within hm ((le_max_right ..).trans (le_max_right ..)))

end
end Conditioning.Bridges
