import RandomGrid.Heavy

/-! Early reveal steps have small heavy mass whenever the total
information cost is O(v). -/
namespace RandomGrid.Tagged
open Finset Real Coupling Filter Topology
noncomputable section
variable {n k r i j : ℕ} {q : ℝ}

def G (hq : 1 < q) (hs : 0 < overlapSum (grid n) (layer (grid n) k) r q) :=
  (gridLaw hq hs).stepInfo isRed q (prior isRed ((r:ℝ)/k) ((grid n).card:ℝ))

def removed (hq : 1 < q) (hs : 0 < overlapSum (grid n) (layer (grid n) k) r q)
    (d : ℝ) (i : ℕ) :=
  let L := gridLaw hq hs
  L.expect i (fun a => heavy (alphabet (grid n)) (L.nextProb a) (exp d / (grid n).card))

theorem G_step (hq : 1 < q) (hs : 0 < overlapSum (grid n) (layer (grid n) k) r q)
    (hn : 0 < n) (hi : i+1 < k) : G hq hs i ≤ G hq hs (i+1) := by
  let L := gridLaw hq hs
  let u : Letter n → ℝ := prior isRed ((r:ℝ)/k) ((grid n).card:ℝ)
  have hN : (0:ℝ) < (grid n).card := by rw [grid_size]; positivity
  have hf := red_frequency grid_sub grid_card (by omega : 0 < k) hq hs
  have hc (z : Letter n) : 0 ≤ coeff isRed q z := by unfold coeff; split <;> linarith
  apply sub_nonneg.mp
  refine le_trans ?_ (blocking_step hq hs hi _ u hc (L.prior_support isRed hN hf i (by omega)))
  apply sum_nonneg
  intro a _
  refine mul_nonneg (L.nn a) ?_
  unfold pastCost
  apply sum_nonneg
  intro y _
  apply sum_nonneg
  intro z _
  refine mul_nonneg (mul_nonneg (mul_nonneg (L.next_nn _ _) (L.next_nn _ _)) (hc z)) ?_
  apply List.sum_nonneg
  intro t ht
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp ht
  unfold indicator
  split <;> norm_num

theorem G_mono (hq : 1 < q) (hs : 0 < overlapSum (grid n) (layer (grid n) k) r q)
    (hn : 0 < n) (hij : i ≤ j) (hj : j < k) : G hq hs i ≤ G hq hs j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (G_step hq hs hn hj)

theorem G_lower (hq : 1 < q) (h2 : q ≤ 2)
    (hs : 0 < overlapSum (grid n) (layer (grid n) k) r q)
    (hn : 0 < n) (hi : i < k) (hr : r ≤ k) : 0 ≤ G hq hs i + 2 := by
  simpa only [zero_mul] using heavy_expect hq h2 hs hn hi hr le_rfl

theorem early_mass (hq : 1 < q) (h2 : q ≤ 2)
    (hs : 0 < overlapSum (grid n) (layer (grid n) k) r q)
    (hn : 0 < n) (hi : i < k) (hr : r ≤ k) {d : ℝ} (hd : 0 ≤ d) :
    ((k:ℝ)-i) * (d * removed hq hs d i) ≤ totalInfo grid_sub grid_card hq hs + 2*k := by
  have hh : (∑ _j ∈ Ico i k, d * removed hq hs d i) ≤
      ∑ j ∈ range k, (G hq hs j + 2) := by
    have hsub : Ico i k ⊆ range k := fun _ ha => mem_range.mpr (mem_Ico.mp ha).2
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
      (fun j hj _ => G_lower hq h2 hs hn (mem_range.mp hj) hr))
    apply sum_le_sum
    intro j hj
    exact (heavy_expect hq h2 hs hn hi hr hd).trans
      (add_le_add_right (G_mono hq hs hn (mem_Ico.mp hj).1 (mem_Ico.mp hj).2) _)
  rw [sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub hi.le,sum_add_distrib,
    sum_const,card_range,nsmul_eq_mul,mul_comm (k:ℝ) 2] at hh
  exact hh

end
end RandomGrid.Tagged
