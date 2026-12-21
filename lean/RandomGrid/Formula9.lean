import RandomGrid.ColourFrequency
import RandomGrid.RedCost

/-! Equation (9) on the tilted law, with no entropy assumptions. -/
namespace RandomGrid.Tagged
open Finset Real Coupling
noncomputable section
variable {V : Type*} [DecidableEq V] {D : Finset V} {F : Finset (Finset V)}
    {r k : ℕ} {q : ℝ}

def totalInfo (hd : ∀ X ∈ F, X ⊆ D) (hk : ∀ X ∈ F, X.card = k)
    (hq : 1 < q) (hs : 0 < overlapSum D F r q) :=
  ∑ i ∈ range k, (markedData hd hk hq hs).ordered.toPrefix.stepInfo isRed q
    (prior isRed ((r:ℝ)/k) D.card) i

theorem formula9 (hd : ∀ X ∈ F, X ⊆ D) (hk : ∀ X ∈ F, X.card = k)
    (hn : 0 < D.card) (hk' : 0 < k) (hr : r ≤ k)
    (hq : 1 < q) (hs : 0 < overlapSum D F r q) :
    log (overlapSum D F r q) ≤
      q*((k:ℝ)*log (D.card:ℝ) - log (k.factorial:ℝ)) -
      (q-1)*r*(log (D.card:ℝ) - log (k:ℝ)) +
      (1+q)*k - totalInfo hd hk hq hs := by
  let L := (markedData hd hk hq hs).ordered.toPrefix
  have hn' : (0:ℝ) < D.card := by exact_mod_cast hn
  have hf := red_frequency hd hk hk' hq hs
  rw [entropy_identity hq hs]
  exact L.tagged_bound isRed hq hn' hk' hr hf (L.prior_support isRed hn' hf)
    (ordered_pair_entropy hd hk hq hs) (red_cost hd hk hk' hq hs)

theorem grid_sub {n k : ℕ} : ∀ X ∈ layer (grid n) k, X ⊆ grid n :=
  fun _ h => (mem_layer.mp h).1.1
theorem grid_card {n k : ℕ} : ∀ X ∈ layer (grid n) k, X.card = k :=
  fun _ h => (mem_layer.mp h).1.2

theorem grid_formula9 {n : ℕ} (hn : 0 < n) (hk : 0 < k) (hr : r ≤ k)
    (hq : 1 < q) (hs : 0 < overlapSum (grid n) (layer (grid n) k) r q) :
    log (overlapSum (grid n) (layer (grid n) k) r q) ≤
      q * freeLog n k - (q-1)*r*(log ((grid n).card:ℝ) - log (k:ℝ)) +
      (1+q)*k - totalInfo grid_sub grid_card hq hs := by
  have hN : (0:ℝ) < (grid n).card := by rw [grid_size]; positivity
  exact formula9 grid_sub grid_card (by exact_mod_cast hN) hk hr hq hs

end
end RandomGrid.Tagged
