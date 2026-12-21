import RandomGrid.Symmetrize

/-! From the information increment to the geometric triple mass. -/
namespace RandomGrid.Tagged
open Finset Coupling
noncomputable section
variable {n k r i : ℕ} {q η : ℝ}

def tripleMass (L : PrefixLaw (alphabet (grid n)) k) (q P η : ℝ)
    (a : List (Letter n)) :=
  retainedMass (alphabet (grid n)) (L.nextProb a) (fun x => L.nextProb (x::a)) q P η

theorem retained_increment (hq : 1 < q)
    (hs : 0 < overlapSum (grid n) (layer (grid n) k) r q)
    (hn : 0 < n) (hi : i+2 < k) (hu : η < 1) (P : ℝ) :
    let L := gridLaw hq hs
    ((i:ℝ)+1) * (q * (1-η)^2 * L.expect i (tripleMass L q P η)) ≤
      G hq hs (i+2) - G hq hs (i+1) := by
  let L := gridLaw hq hs
  have hh : q*(1-η)^2 * L.expect i (tripleMass L q P η) ≤
      L.expect i (starCost L (coeff isRed q)) := by
    unfold PrefixLaw.expect
    rw [mul_sum]
    apply sum_le_sum
    intro a _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (symmetrize hq (L.next_nn a) (K := fun x => L.nextProb (x::a))
        (fun x => L.next_nn _) hu P _) (L.nn a)
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (i:ℝ)+1)).trans (blocking hq hs hn hi)

end
end RandomGrid.Tagged
