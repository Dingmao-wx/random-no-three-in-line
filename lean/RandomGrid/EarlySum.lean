import RandomGrid.InitialTest
import RandomGrid.PairError

/-! A finite lower bound using only tests of the one-site marginal. -/
namespace RandomGrid.Tagged
open Finset Real Coupling
noncomputable section
variable {n k r m : ℕ} {q : ℝ}

theorem initial_mass (hq : 1 < q)
    (hs : 0 < overlapSum (grid n) (layer (grid n) k) r q) (hk : 0 < k) :
    ∑ x ∈ alphabet (grid n), initial (gridLaw hq hs) q x =
      1 - (1-q^(-(1/3:ℝ))) * ((r:ℝ)/k) := by
  let L := gridLaw hq hs
  have hr : ∑ x ∈ alphabet (grid n), (if isRed x then L.mass [x] else 0) = (r:ℝ)/k :=
    red_frequency grid_sub grid_card hk hq hs
  have ht := L.children 0 hk [] (by simp [words])
  rw [L.root] at ht
  conv_rhs => lhs; rw [← ht]
  rw [← hr, mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  change L.mass [x] * factor q x = _
  unfold factor
  split <;> ring

theorem early_loss (L : PrefixLaw (alphabet (grid n)) k) (hm : m+2 ≤ k) :
    ∑ i ∈ range m, weight m i * informationLoss L i ≤
      (k:ℝ)^2 * log (2*((grid n).card:ℝ)) := by
  obtain ⟨j,rfl⟩ : ∃ j, k = j+2 := ⟨k-2,by omega⟩
  push_cast
  refine le_trans ?_ (weighted_loss L)
  have hj : m ≤ j := by omega
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun i => weight j i * informationLoss L i)
    (range_mono hj) ?_)
  · apply sum_le_sum
    intro i hi
    have := mem_range.mp hi
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (sub_le_sub (by exact_mod_cast hj : (m:ℝ) ≤ j) le_rfl) (by positivity))
      (loss_nn L (by omega))
  · intro i hi _
    have he := mem_range.mp hi
    have hi' : (i:ℝ) ≤ j := by exact_mod_cast he.le
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hi') (by positivity)) (loss_nn L (by omega))

theorem early_sum {α : Type*} {I : Finset α} {lines : α → Finset (Letter n)}
    (H : LineFamily I lines (alphabet (grid n))) (hq : 1 < q) (h2 : q ≤ 2)
    (hs : 0 < overlapSum (grid n) (layer (grid n) k) r q)
    (hn : 0 < n) (hr : r ≤ k) (hm : m+2 ≤ k) {η d U B A ε : ℝ}
    (he : 0 < η) (hu : η < 1) (u : α → ℝ) (hU : 0 ≤ U)
    (ht : ∀ a ∈ I, u a ∈ Set.Icc (0:ℝ) U) (hb : 0 ≤ B)
    (hB : ∀ x ∈ alphabet (grid n), coefficient I lines u x ≤ B)
    (ha : A ≤ testSum I lines u (exp d / (grid n).card) (initial (gridLaw hq hs) q))
    (hl : ∀ i < m, removed hq hs d i ≤ ε) :
    q*(1-η)^2 * (((m+2).choose 3:ℝ) * (A - B*ε) -
      (288*U/offCost η) * ((k:ℝ)^2 * log (2*((grid n).card:ℝ)))) - 2*k ≤
        totalInfo grid_sub grid_card hq hs := by
  let L := gridLaw hq hs
  let a := q*(1-η)^2
  let c := 288*U/offCost η
  have hq' := zero_lt_one.trans hq
  have h₁ : 0 ≤ a := by unfold a; positivity
  have h₂ : 0 ≤ c := by have := offCost_pos he hu; unfold c; positivity
  have h₀ := G_lower hq h2 hs hn (by omega : 0 < k) hr
  have hsum := sum_info_lower m (G hq hs)
    (fun i => a * ((A-B*ε) - c*informationLoss L i)) (by linarith only [h₀])
    (G_step hq hs hn (by omega)) (by
      intro i hi
      refine le_trans ?_ (projected_step H hq hs hn (by omega : i+2 < k)
        (show 0 ≤ exp d / (grid n).card by positivity) he hu u hU ht)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ h₁
      refine sub_le_sub ?_ le_rfl
      exact (sub_le_sub ha (mul_le_mul_of_nonneg_left (hl i hi) hb)).trans
        (retained_test H u hB L (by omega) hq _))
  have heq (i : ℕ) : weight m i * (a * ((A-B*ε)-c*informationLoss L i)) =
      a * (weight m i * (A-B*ε) - c * (weight m i * informationLoss L i)) := by ring
  simp_rw [heq] at hsum
  rw [← mul_sum,sum_sub_distrib,← sum_mul,triple_sum,← mul_sum] at hsum
  have hcost := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (early_loss L hm) h₂) h₁
  have htail : ∑ i ∈ range (m+2), (G hq hs i + 2) ≤ ∑ i ∈ range k, (G hq hs i + 2) :=
    sum_le_sum_of_subset_of_nonneg (range_mono hm)
      (fun i hi _ => G_lower hq h2 hs hn (mem_range.mp hi) hr)
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat] at htail
  change a * (_ - c * _) - 2*k ≤ ∑ i ∈ range k, G hq hs i
  linarith only [hsum,hcost,htail]

end
end RandomGrid.Tagged
