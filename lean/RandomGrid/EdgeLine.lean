import RandomGrid.TiltedRisk
import RandomGrid.LoadSum

/-! Incident line of an ordered risk pair and the deterministic
cost of all contributions with a prescribed successful endpoint. -/
namespace RandomGrid.Scan.Params
open Real Finset
noncomputable section
open scoped Classical
variable {n : ℕ} {c : Params n} {s : State n} {x i j : Point n}
  {S : Finset (Edge n)} {e : Edge n}

theorem prior.keys (h : prior x j i) : key (joinDir x j) i = key (joinDir x j) x := by
  have hh := (key_iff_collinear h.ne.1 (joined j i)).mpr h.2.2
  rw [join_eq h.ne.2.1 hh.symm]
  exact (joined j i).symm.trans hh

theorem prior.directions (h : prior x j i) :
    joinDir x j = joinDir x i ∧ joinDir j i = joinDir x j :=
  ⟨(join_eq h.ne.2.2 h.keys.symm).symm,
    join_eq h.ne.1 ((joined x j).symm.trans h.keys.symm)⟩

theorem in_pairs (he : e ∈ pairs x) : prior x e.1 e.2 := (mem_filter.mp he).2

def row (S : Finset (Edge n)) (j : Point n) := S.filter (fun e => e.1 = j)

theorem Reached.row_le (hs : c.Reached s) (hS : S ⊆ pairs x) (j : Point n) :
    ∑ e ∈ row S j, paid s e ≤ c.limit (joinDir x j) x * hit s j := by
  let d := joinDir x j
  have hi : Set.InjOn (fun e : Edge n => e.2) (↑(row S j) : Set (Edge n)) := by
    intro a ha b hb he
    have ha' : a.1 = j := (mem_filter.mp (show a ∈ row S j from ha)).2
    have hb' : b.1 = j := (mem_filter.mp (show b ∈ row S j from hb)).2
    exact Prod.ext (ha'.trans hb'.symm) he
  have ht : (row S j).image Prod.snd ⊆ through d x := by
    intro i h
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    rw [mem_through]
    unfold d
    rw [← (mem_filter.mp he).2]
    exact (in_pairs (hS (mem_filter.mp he).1)).keys
  have hh := hs.P_cap d x
  rw [(hs.line_sums d x).1] at hh
  have hu := (sum_le_sum_of_subset_of_nonneg ht
    (fun i _ _ => (hs.record_nn i none).1)).trans hh
  rw [sum_image hi] at hu
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hu (hit_nn s j))
  rw [sum_mul]
  apply sum_congr rfl
  intro e he
  rw [paid,(mem_filter.mp he).2,mul_comm]

theorem Reached.rows_le (hs : c.Reached s) (hS : S ⊆ pairs x)
    (J : Finset (Point n)) (hj : ∀ e ∈ S, e.1 ∈ J) :
    ∑ e ∈ S, paid s e ≤ ∑ j ∈ J, c.limit (joinDir x j) x * hit s j := by
  rw [← sum_fiberwise_of_maps_to hj]
  exact sum_le_sum fun j _ => hs.row_le hS j

theorem Tuning.limit_height (h : c.Tuning) (d : Dir n) (x : Point n) :
    c.limit d x ≤ 2*(1/(ht d:ℝ)+2/logN n^12) := by
  have hp := h.log_pos
  have hb : c.β ≤ 1/logN n^12 := by
    rw [h.beta]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (pow_le_pow_right₀ (by linarith [h.large]) (by decide))
  rw [limit,h.tau,show 2/logN n^12 = 1/logN n^12+1/logN n^12 by ring]
  linarith [h.load_height d x,hb]

theorem limit_nn (c : Params n) (d : Dir n) (x : Point n) : 0 ≤ c.limit d x :=
  mul_nonneg (by norm_num) (add_nonneg (add_nonneg (load_nn c.nonneg d x) c.tau) c.beta.1)

theorem limit_le_two (c : Params n) (d : Dir n) (x : Point n) : c.limit d x ≤ 2 := by
  unfold limit
  linarith [c.load d x,c.beta.2]

end
end RandomGrid.Scan.Params
