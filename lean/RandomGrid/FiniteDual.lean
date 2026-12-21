import RandomGrid.DualMinimum
import RandomGrid.UniformTest

/-! Existence and finiteness for the minimax constant. -/
namespace RandomGrid.Directions
open Filter Real Finset Coupling Tagged MeasureTheory
noncomputable section

theorem uniform_budget :
    ∀ᶠ n : ℕ in atTop, ∑ a ∈ family n (1/6), (lineShare n a)^3 ≤
      unitCost n * (32*constant + 1/8) := by
  have hf : ∀ l : Label, Regular (fun _ => 1) 1 0 := by
    intro l
    exact ⟨zero_le_one,le_rfl,fun _ _ => by simp,fun _ _ _ _ => by simp⟩
  let C := 8*(directionBound 1 0 + 6/π^2*1)
  filter_upwards [eventually_gt_atTop (0:ℕ),small_term (64*C) (by norm_num : (0:ℝ)<1/8)]
    with n hn hs
  have hh := (abs_le.mp (four_labels (F := fun _ _ => 1) hf hn
    (by norm_num : (0:ℝ)<1/6) (by norm_num))).2
  rw [average_one] at hh
  refine (share_sum hn (by norm_num : (0:ℝ)<1/6)).trans ?_
  have hl := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 64/(n:ℝ)^2)
  unfold C at hs
  simp only [unitCost,div_eq_mul_inv] at hs hl ⊢
  linarith only [hl,hs]

theorem payoff_cap {T : Test} {B K : ℝ} (ht : Admissible T B K)
    (h : ∀ x : Box, 64*constant + 1 < payoff T x) : False := by
  have hd : (0:ℝ) < 1/6 := by norm_num
  have hu : (1:ℝ)/6 < 1/4 := by norm_num
  obtain ⟨n,hn,hl,hb,hsite,hoff⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((logN_top.eventually_gt_atTop 0).and (uniform_budget.and
      ((ht.uniform_site hd hu (by norm_num : (0:ℝ) < 1/8)).and
        (small_term (offsetError B K) (by norm_num : (0:ℝ)<1/8)))))).exists
  let I := family n (1/6)
  let u := assign n (1/6) T
  let c := unitCost n * (32*constant + 1/4) + offset I u 0
  have hp : 0 < unitCost n := by unfold unitCost; positivity
  have hs : ∀ x ∈ grid n, c ≤ coefficient I (PrimitiveLine.sites n) u (x,false) := by
    intro x hx
    have ha := h ⟨embed x,embed_mem x⟩
    change 64*constant + 1 < potential T (embed x) - penalty T at ha
    have he := coefficient_eq (δ := 1/6) T (x,false) (by simp [alphabet,hx])
    change coefficient I (PrimitiveLine.sites n) u (x,false) = siteSum n (1/6) T (embed x) at he
    rw [he]
    have hr := (abs_le.mp (hsite _ (embed_mem x))).1
    unfold c I u
    linarith only [mul_lt_mul_of_pos_left ha hp,hr,hoff,ht.offset_error hn hd hu]
  have he := sum_le_sum hs
  rw [sum_const,nsmul_eq_mul,grid_size] at he
  have hm : c ≤ (∑ x ∈ grid n, coefficient I (PrimitiveLine.sites n) u (x,false))/(n:ℝ)^2 := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact he
  have hl' := (uniform_test_upper I u (n := n) (fun a ha => (ht.assigned hn a ha).1)).trans hb
  unfold c at hm
  linarith only [hm,hl',hp]

theorem finite_bound : 64*constant + 1 ∈ bounds := by
  rcases energy_alternative (64*constant+1) with ⟨f,⟨T,B,K,ht,hf⟩,hg⟩ | hh
  · exact (payoff_cap ht (fun x => (hg x).trans_eq (hf x))).elim
  · exact hh

theorem finite_dual : 0 < dualConstant ∧ dualConstant ≤ 64*constant+1 ∧
    EnergyFloor dualConstant ∧ DualLower dualConstant ∧
    ∃ μ : Measure Box, IsProbabilityMeasure μ ∧ EnergyLE μ dualConstant := by
  have hn : bounds.Nonempty := ⟨_,finite_bound⟩
  obtain ⟨hl,he⟩ := dual_floor hn
  exact ⟨lt_of_lt_of_le (by unfold constant; positivity) hl,
    csInf_le ⟨_,bounds_lower⟩ finite_bound,he,he.uniform,attained hn⟩

end
end RandomGrid.Directions
