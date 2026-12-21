import RandomGrid.ExcludeRight

/-! Retaining admissible pairs after all previous endpoints have
been excluded. Only charged trials enter the loss estimate. -/
namespace RandomGrid.Scan.Params
open Finset Real
noncomputable section
open scoped Classical
variable {n : ℕ} {c : Params n} {s : State n} {x : Point n}
  {F : Finset (Point n)} {e : Edge n}

def eligible (c : Params n) (x : Point n) (F : Finset (Point n)) :=
  (highPairs x).filter (fun e => ∀ u ∈ F, ¬c.conflict x u e)

theorem Tuning.loss (h : c.Tuning) (hs : c.process.Reach (order n) (initial n) s)
    (hx : x ∉ F) :
    (∑ e ∈ highPairs x \ c.eligible x F, paid s e) ≤ F.card*(450/logN n^2) := by
  let S := highPairs x \ c.eligible x F
  let f := fun (u : Point n) e => if c.conflict x u e then paid s e else 0
  have hp (u : Point n) (e : Edge n) : 0 ≤ f u e := by
    unfold f
    split
    · exact (c.reached_final hs).paid_nn e
    · exact le_rfl
  have he (e : Edge n) (he : e ∈ S) : paid s e ≤ ∑ u ∈ F, f u e := by
    obtain ⟨ha,hb⟩ := mem_sdiff.mp he
    have hn : ¬∀ u ∈ F, ¬c.conflict x u e := fun ht => hb (mem_filter.mpr ⟨ha,ht⟩)
    push_neg at hn
    obtain ⟨u,hu,hc⟩ := hn
    exact le_trans (le_of_eq (if_pos hc).symm) (single_le_sum (fun v _ => hp v e) hu)
  refine (sum_le_sum he).trans ?_
  rw [sum_comm,← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro u hu
  have hn : x ≠ u := fun h' => hx (h' ▸ hu)
  unfold f
  rw [← sum_filter]
  exact h.excluded hs hn ((filter_subset _ _).trans sdiff_subset) (fun e he => (mem_filter.mp he).2)

theorem Tuning.available_pairs (h : c.Tuning) (hs : c.process.Reach (order n) (initial n) s)
    (hl : 200 ≤ logN n) (hx : x ∉ F) (hf : (F.card:ℝ) ≤ 2*logN n)
    (hi : logN n/4 < I x s) :
    logN n/5 ≤ ∑ e ∈ c.eligible x F, paid s e := by
  have hp := h.log_pos
  have he := (h.loss hs hx).trans
    (mul_le_mul_of_nonneg_right hf (by positivity : 0 ≤ 450/logN n^2))
  have hu : 2*logN n*(450/logN n^2) ≤ logN n/20 := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    have hh : 18000 ≤ logN n^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right hh hp.le]
  have ht : c.eligible x F ⊆ highPairs x := filter_subset _ _
  unfold I at hi
  rw [← sum_sdiff ht] at hi
  linarith only [hi,he,hu]

theorem base_pairs (c : Params n) (x : Point n) (F : Finset (Point n)) :
    ∑ e ∈ c.eligible x F, c.u e.1*c.u e.2 ≤ risk scanRank c.u x := by
  rw [← edge_risk]
  exact sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans (filter_subset _ _))
    (fun e _ _ => mul_nonneg (c.nonneg _) (c.nonneg _))

end
end RandomGrid.Scan.Params
