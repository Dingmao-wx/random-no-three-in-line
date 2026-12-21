import RandomGrid.Forced
import RandomGrid.Exchange

/-! The blocking inequality of §4, including the precise history factor.
The expectation is over the first i draws; the next site x is distinguished
from the i+1 past draws at the information increment. -/
namespace RandomGrid.Tagged
open Finset Real Coupling
noncomputable section
variable {n k r i : ℕ} {q : ℝ}

def starCost (L : PrefixLaw (alphabet (grid n)) k) (c : Letter n → ℝ)
    (a : List (Letter n)) :=
  ∑ y ∈ alphabet (grid n), ∑ z ∈ alphabet (grid n), ∑ x ∈ alphabet (grid n),
    L.nextProb a x * ((L.nextProb (x::a) y * L.nextProb (x::a) z * c z) * indicator y z x)

def pastCost (L : PrefixLaw (alphabet (grid n)) k) (c : Letter n → ℝ)
    (a : List (Letter n)) :=
  ∑ y ∈ alphabet (grid n), ∑ z ∈ alphabet (grid n),
    L.nextProb a y * L.nextProb a z * c z * (a.map (indicator y z)).sum

theorem past_exchange (hq : 1 < q)
    (hs : 0 < overlapSum (grid n) (layer (grid n) k) r q) (hi : i < k)
    (c : Letter n → ℝ) :
    let L := gridLaw hq hs
    L.expect (i+1) (pastCost L c) = ((i:ℝ)+1) * L.expect i (starCost L c) := by
  let P := (markedData grid_sub grid_card hq hs).ordered
  let L := P.toPrefix
  let s := alphabet (grid n)
  have he (j : ℕ) (F : List (Letter n) → Letter n → Letter n → ℝ) :
      L.expect j (fun a => ∑ y ∈ s, ∑ z ∈ s, F a y z) =
        ∑ y ∈ s, ∑ z ∈ s, L.expect j (fun a => F a y z) := by
    unfold PrefixLaw.expect
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl (fun _ _ => sum_comm)
  change L.expect (i+1) (pastCost L c) = ((i:ℝ)+1) * L.expect i (starCost L c)
  unfold pastCost starCost
  rw [he, he, mul_sum]
  apply sum_congr rfl
  intro y _
  rw [mul_sum]
  apply sum_congr rfl
  intro z _
  exact P.exchange_expect hi (indicator y z) (fun p => p y * p z * c z)

theorem blocking_step (hq : 1 < q)
    (hs : 0 < overlapSum (grid n) (layer (grid n) k) r q) (hi : i+1 < k)
    (c u : Letter n → ℝ) (hc : ∀ z, 0 ≤ c z)
    (hu : ∀ a ∈ words (alphabet (grid n)) i, ∀ z ∈ alphabet (grid n),
      u z = 0 → (gridLaw hq hs).nextProb a z = 0) :
    let L := gridLaw hq hs
    L.expect i (pastCost L c) ≤
      L.expect (i+1) (fun a => info (alphabet (grid n)) (L.nextProb a) c u) -
      L.expect i (fun a => info (alphabet (grid n)) (L.nextProb a) c u) := by
  let L := gridLaw hq hs
  let s := alphabet (grid n)
  let f := fun a => info s (L.nextProb a) c u
  change L.expect i (pastCost L c) ≤ L.expect (i+1) f - L.expect i f
  rw [L.cost_step (show i < k by omega)]
  apply L.expect_mono
  intro a ha hp
  have hh := L.step hi ha hp
  simp only [mul_sub,sum_sub_distrib,← sum_mul,hh.total,one_mul]
  unfold f
  rw [hh.increment_eq c u (hu a ha)]
  unfold increment pastCost
  apply sum_le_sum
  intro y hy
  rw [mul_sum]
  exact sum_le_sum fun z hz => blocked_term hq hs hp hh c y z hy hz (hc z)

theorem blocking (hq : 1 < q)
    (hs : 0 < overlapSum (grid n) (layer (grid n) k) r q)
    (hn : 0 < n) (hi : i+2 < k) :
    let L := gridLaw hq hs
    let u : Letter n → ℝ := prior isRed ((r:ℝ)/k) ((grid n).card:ℝ)
    ((i:ℝ)+1) * L.expect i (starCost L (coeff isRed q)) ≤
      L.stepInfo isRed q u (i+2) - L.stepInfo isRed q u (i+1) := by
  let L := gridLaw hq hs
  let u : Letter n → ℝ := prior isRed ((r:ℝ)/k) ((grid n).card:ℝ)
  have hN : (0:ℝ) < (grid n).card := by rw [grid_size]; positivity
  have hf := red_frequency grid_sub grid_card (by omega : 0 < k) hq hs
  have hc (z : Letter n) : 0 ≤ coeff isRed q z := by unfold coeff; split <;> linarith
  exact (past_exchange hq hs (by omega : i < k) (coeff isRed q)).symm.le.trans
    (blocking_step hq hs hi _ u hc (L.prior_support isRed hN hf (i+1) (by omega)))

end
end RandomGrid.Tagged
