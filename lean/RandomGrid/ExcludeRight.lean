import RandomGrid.Billed
import RandomGrid.ExcludeLeft

/-! For a second endpoint close to u but off xu, Q supplies the
necessary charge. The remaining pairs are treated by their first endpoint. -/
namespace RandomGrid.Scan.Params
open Finset Real
noncomputable section
open scoped Classical
variable {n : ℕ} {c : Params n} {s : State n} {x u : Point n} {S : Finset (Edge n)}
  {e : Edge n}

def conflict (c : Params n) (x u : Point n) (e : Edge n) :=
  e.1 ∈ c.forbidden x u ∨ ht (joinDir u e.2) ≤ c.E

theorem off_if_allowed (hu : x ≠ u) (hp : e ∈ pairs x)
    (he : e.1 ∉ c.forbidden x u) : off x u e.2 := by
  have hh := in_pairs hp
  intro ht
  have hk := (key_iff_collinear hu (joined x u)).mpr ht
  have hd := (join_eq hh.ne.2.2 hk).symm.trans hh.directions.1.symm
  apply he
  apply mem_union_left
  rw [mem_through,hd]
  exact (joined _ _).symm

theorem excluded_right (hs : c.process.Reach (order n) (initial n) s)
    (hu : x ≠ u) (hS : S ⊆ pairs x)
    (he : ∀ e ∈ S, e.1 ∉ c.forbidden x u ∧ ht (joinDir u e.2) ≤ c.E) :
    ∑ e ∈ S, paid s e ≤ 4*c.ρ := by
  have hr := c.reached_final hs
  have hh := mul_le_mul_of_nonneg_left (c.bill_bound x u hs) (by norm_num : (0:ℝ) ≤ 2)
  refine le_trans (hr.columns_le hS (c.billed s x u) ?_ ?_) (hh.trans_eq (by ring))
  · intro i
    unfold billed
    split
    · exact (hr.record_nn i none).1
    · exact le_rfl
  · intro e h hw
    obtain ⟨ha,hb⟩ := he e h
    have hc : c.covered s x u e.2 :=
      ⟨off_if_allowed hu (hS h) ha,hb,e.1,hw,in_pairs (hS h)⟩
    rw [billed,if_pos hc]

theorem Tuning.conflict_cost (h : c.Tuning) :
    6/logN n^8*(2+18*(c.E:ℝ)^2)+4*c.ρ ≤ 450/logN n^2 := by
  have hp := h.log_pos
  have hl : 1 ≤ logN n := by linarith [h.large]
  have he : (c.E:ℝ) ≤ 2*logN n^3 := by rw [h.cut]; exact ceil_twice (one_le_pow₀ hl)
  have hh : 2+18*(c.E:ℝ)^2 ≤ 74*logN n^6 := by
    linarith [pow_le_pow_left₀ (Nat.cast_nonneg _) he 2,one_le_pow₀ (n := 6) hl]
  have hr : c.ρ ≤ 1/logN n^2 := by
    rw [h.rho]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_right₀ hl (by decide))
  have hu := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 6/logN n^8)
  rw [show 6/logN n^8*(74*logN n^6) = 444*(1/logN n^2) by field_simp; ring] at hu
  rw [show 450/logN n^2 = 450*(1/logN n^2) by ring]
  linarith [show 0 ≤ 1/logN n^2 by positivity]

theorem Tuning.excluded (h : c.Tuning)
    (hs : c.process.Reach (order n) (initial n) s) (hu : x ≠ u) (hS : S ⊆ highPairs x)
    (he : ∀ e ∈ S, c.conflict x u e) :
    ∑ e ∈ S, paid s e ≤ 450/logN n^2 := by
  rw [← sum_filter_add_sum_filter_not S (fun e => e.1 ∈ c.forbidden x u)]
  refine (add_le_add (h.excluded_left (c.reached_final hs) ((filter_subset _ _).trans hS) u
    (fun e hm => (mem_filter.mp hm).2)) (excluded_right hs hu
      ((filter_subset _ _).trans (hS.trans (filter_subset _ _))) ?_)).trans h.conflict_cost
  intro e hm
  obtain ⟨ha,hb⟩ := mem_filter.mp hm
  exact ⟨hb,(he e ha).resolve_left hb⟩

end
end RandomGrid.Scan.Params
