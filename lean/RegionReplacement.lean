import MovePrices

/-! One-coordinate product replacement for a fixed-size sample of a hypergraph.
The prices depend on the full family and on the chosen score, never on the test. -/
namespace Conditioning.Bridges
open Finset Real Stein Slices Decouple
noncomputable section
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
variable [Fintype α] {m K J : ℕ} {p R d t : ℝ}
variable (H : Finset (Finset α)) (r : Finset α → ℕ) (w : Score α)
variable (U : ι → Finset α) (l : List ι)

def directPrice (a b c d ν : ℝ) :=
  ν*(a+d)*(6/√ν) + ν*(b+c)*(2*(6/√ν))

def smoothPrice (s t B k : ℕ) (a b c d e ν : ℝ) :=
  2*((s+1:ℝ)*(factor s k * ((a+d+e)*t+2*(2*b)+2*(2*c)*B))) +
    (ν*(a+d)*(6/√ν) + ν*(b+c)*(2*(6/√ν)/t) + (s+1:ℝ)*(t*(6/√ν)))

def price (m K width B k : ℕ) (p R d t ν : ℝ) :=
  let a := endpointPrice H w m p
  let b := rankPrice H r w K m p d
  let c := isolatePrice H w K m p R t
  let u := regionPrice H U l m p sourceCost
  let v := regionPrice H U l m p targetCost
  min (directPrice a b c u ν) (smoothPrice l.length width B k a b c u v ν)

def sample (m : ℕ) := law (observe H r (tally U)) m

theorem replace_region (hr : RankOf H r) (hl : ∀ x, Legal H {x})
    (he : ExtendsFree H w) (G : Links α K) (hg : Detects H G w)
    (G' : Links α J) (hg' : Detects H G' (white α)) (hR : ∀ y, row G' y ≤ R)
    (hs : Separate U) (hi : ∀ i, i ∈ l)
    (h : Central α p m) (h' : Central α p (m+1))
    (hp : 0 < gap H w p) (hd : 0 < d) (ht : 0 < t)
    (hμ : ∀ i, 0 < (freeWeight H (U i)).total p)
    {width B : ℕ} (hw : 0 < width) (hB : 0 < B) (k : ℕ) (hk : width ≤ B^k)
    (i : ι) {f : (Option ι → ℕ) → ℝ} (hf : Bounded f 1) :
    let ν := (freeWeight H (U i)).total p
    |sample H r U (m+1) f - sample H r U (m+1) (replaceAt (axis (some i)) ν f)| ≤
      price H r w U l m K width B k p R d t ν := by
  let P := prices H r w U l hr hl he G hg G' hg' hR hs hi h h' hp hd ht
  let ch := families H r U l hr hs hi hμ m
  have hx : some i ∈ directions l := List.mem_map.mpr ⟨i,hi i,rfl⟩
  refine le_min (slice_direct P (ch (some i) hx) hf) ?_
  have hh := slice_poisson P (le_max_left ..) (le_max_left ..) (le_max_left ..)
    (region_price_nn H U l m p sourceCost) (region_price_nn H U l m p targetCost)
    ch hx hw hB k hk hf
  simp only [directions,List.length_map] at hh
  exact hh

end
end Conditioning.Bridges
