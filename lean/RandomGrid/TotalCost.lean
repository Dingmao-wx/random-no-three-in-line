import RandomGrid.DirectionSum

/-! From one-step increments to the full information cost. -/
namespace RandomGrid.Tagged
open Finset Real Coupling
noncomputable section

theorem pairs_sum (m : ℕ) :
    ∑ i ∈ range m, ((i:ℝ)+1) = ((m+1).choose 2:ℝ) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [sum_range_succ,ih, Nat.choose_succ_succ (m+1) 1,Nat.cast_add,Nat.choose_one_right]
    push_cast
    ring

def weight (m i : ℕ) := ((m:ℝ)-i)*((i:ℝ)+1)

theorem triple_sum (m : ℕ) : ∑ i ∈ range m, weight m i = ((m+2).choose 3:ℝ) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have he (i : ℕ) : weight (m+1) i = weight m i + ((i:ℝ)+1) := by
      unfold weight; push_cast; ring
    rw [sum_range_succ]
    simp_rw [he]
    rw [sum_add_distrib,ih,show weight m m = 0 by simp [weight],zero_add,
      add_assoc,← sum_range_succ (fun i => (i:ℝ)+1) m,pairs_sum]
    rw [show m.succ+2 = (m+2)+1 by omega, Nat.choose_succ_succ (m+2) 2,Nat.cast_add]
    ring

theorem total_increments (f : ℕ → ℝ) (k : ℕ) :
    (∑ i ∈ range k, f i) =
    k * f 0 + ∑ i ∈ range k, ((k:ℝ)-1-i)*(f (i+1)-f i) := by
  have he := sum_range_sub (fun i => ((k:ℝ)-i)*f i) k
  have hh : ∀ i : ℕ, ((k:ℝ)-(i+1:ℕ))*f (i+1) - ((k:ℝ)-i)*f i =
      ((k:ℝ)-1-i)*(f (i+1)-f i) - f i := by
    intro i
    push_cast
    ring
  simp_rw [hh] at he
  rw [sum_sub_distrib] at he
  push_cast at he
  linarith

theorem sum_info_lower (m : ℕ) (f B : ℕ → ℝ)
    (h₀ : -2 ≤ f 0) (hm : f 0 ≤ f 1)
    (h : ∀ i < m, ((i:ℝ)+1)*B i ≤ f (i+2)-f (i+1)) :
    (∑ i ∈ range m, weight m i * B i) - 2*((m:ℝ)+2) ≤ ∑ i ∈ range (m+2), f i := by
  have he := total_increments f (m+2)
  rw [sum_range_succ (n := m+1) (f := fun i => (((m+2:ℕ):ℝ)-1-i)*(f (i+1)-f i)),
    sum_range_succ' (n := m) (f := fun i => (((m+2:ℕ):ℝ)-1-i)*(f (i+1)-f i))] at he
  push_cast at he
  have hl : (∑ i ∈ range m, weight m i * B i) ≤
      ∑ i ∈ range m, ((m:ℝ)+2-1-(i+1))*(f (i+2)-f (i+1)) := by
    apply sum_le_sum
    intro i hi
    have hh : (i:ℝ) < m := by exact_mod_cast mem_range.mp hi
    rw [weight,mul_assoc,show (m:ℝ)+2-1-(i+1)=m-i by ring]
    exact mul_le_mul_of_nonneg_left (h i (mem_range.mp hi)) (sub_nonneg.mpr hh.le)
  have hm' := mul_le_mul_of_nonneg_left hm (show 0 ≤ (m:ℝ)+1 by positivity)
  have h₀' := mul_le_mul_of_nonneg_left h₀ (show 0 ≤ (m:ℝ)+2 by positivity)
  linarith only [hl,he,hm',h₀']

variable {n k r : ℕ} {q : ℝ}

theorem loss_budget (L : PrefixLaw (alphabet (grid n)) (k+1)) :
    ∑ i ∈ range k, informationLoss L i ≤ log (2*((grid n).card:ℝ)) := by
  have he (i : ℕ) : informationLoss L i = L.reveal.loss (fun _ => 1) i :=
    (L.weighted_history i (fun a => increment (alphabet (grid n)) (L.nextProb a)
      (fun _ => 1) (fun x => L.nextProb (x::a)))).symm
  simp_rw [he]
  have hh := L.reveal.total_loss
  simpa [alphabet,card_product,mul_comm] using hh

theorem projected_sum {α : Type*} {I : Finset α} {lines : α → Finset (Letter n)}
    (L : LineFamily I lines (alphabet (grid n))) (hq : 1 < q) (h2 : q ≤ 2)
    (hs : 0 < overlapSum (grid n) (layer (grid n) (k+2)) r q)
    (hn : 0 < n) (hr : r ≤ k+2) {η P U : ℝ}
    (hP : 0 ≤ P) (he : 0 < η) (hu : η < 1)
    (u : α → ℝ) (hU : 0 ≤ U) (ht : ∀ d ∈ I, u d ∈ Set.Icc (0:ℝ) U) :
    let M := gridLaw hq hs
    (∑ i ∈ range k, weight k i * (q*(1-η)^2 * (M.expect i
      (fun a => testSum I lines u P (retain (M.nextProb a) q P)) -
      (288*U/offCost η)*informationLoss M i))) - 2*((k:ℝ)+2) ≤
      totalInfo grid_sub grid_card hq hs := by
  have hh := G_lower hq h2 hs hn (by omega : 0 < k+2) hr
  apply sum_info_lower k (G hq hs) _ (by linarith) (G_step hq hs hn (by omega))
  intro i hi
  exact projected_step L hq hs hn (by omega : i+2 < k+2) hP he hu u hU ht

end
end RandomGrid.Tagged
