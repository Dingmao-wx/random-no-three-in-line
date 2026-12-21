import RandomGrid.Column

/-! Cost of high pairs whose first endpoint lies on a forbidden line. -/
namespace RandomGrid.Scan.Params
open Finset Real
noncomputable section
open scoped Classical
variable {n : ℕ} {c : Params n} {s : State n} {x u i j : Point n} {S : Finset (Edge n)}

def lowAround (c : Params n) (u : Point n) :=
  univ.filter (fun j => ht (joinDir u j) ≤ c.E)

def forbidden (c : Params n) (x u : Point n) :=
  through (joinDir x u) x ∪ c.lowAround u

theorem Reached.nearby (hs : c.Reached s) (u : Point n) :
    ∑ j ∈ c.lowAround u, hit s j ≤ 18*(c.E:ℝ)^2 := by
  have hm (j : Point n) (hj : j ∈ c.lowAround u) : joinDir u j ∈ shortDirs n c.E :=
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩
  rw [← sum_fiberwise_of_maps_to hm]
  have hh (d : Dir n) (_ : d ∈ shortDirs n c.E) :
      ∑ j ∈ (c.lowAround u).filter (fun j => joinDir u j = d), hit s j ≤ 2 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => hit_nn s j)) (hs.two_hits d u)
    intro j hj
    rw [mem_through,← (mem_filter.mp hj).2]
    exact (joined u j).symm
  refine (sum_le_card_nsmul _ _ _ hh).trans ?_
  rw [nsmul_eq_mul]
  have he : ((shortDirs n c.E).card:ℝ) ≤ 9*(c.E:ℝ)^2 := by exact_mod_cast short_card n c.E
  linarith

theorem Reached.forbidden_hits (hs : c.Reached s) (x u : Point n) :
    (∑ j ∈ c.forbidden x u, hit s j) ≤ 2+18*(c.E:ℝ)^2 := by
  have ha := sum_union_inter (s₁ := through (joinDir x u) x) (s₂ := c.lowAround u) (f := hit s)
  have hb := sum_nonneg (s := through (joinDir x u) x ∩ c.lowAround u) (fun j _ => hit_nn s j)
  unfold forbidden
  linarith only [ha,hb,hs.nearby u,hs.two_hits (joinDir x u) x]

theorem Tuning.tall_limit (h : c.Tuning) (d : Dir n) (x : Point n) (hd : cutoff n < ht d) :
    c.limit d x ≤ 6/logN n^8 := by
  have hp := h.log_pos
  have hh : logN n^8 ≤ (ht d:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hd.le)
  have he := div_le_div_of_nonneg_left zero_le_one (by positivity) hh
  have ht' : 2/logN n^12 ≤ 2/logN n^8 := div_le_div_of_nonneg_left (by norm_num)
    (by positivity) (pow_le_pow_right₀ (by linarith [h.large]) (by decide))
  refine (h.limit_height d x).trans ?_
  rw [show 6/logN n^8 = 2*(1/logN n^8+2/logN n^8) by ring]
  linarith

theorem Tuning.excluded_left (h : c.Tuning) (hs : c.Reached s) (hS : S ⊆ highPairs x)
    (u : Point n) (he : ∀ e ∈ S, e.1 ∈ c.forbidden x u) :
    ∑ e ∈ S, paid s e ≤ (6/logN n^8)*(2+18*(c.E:ℝ)^2) := by
  have hp := h.log_pos
  have hh := mul_le_mul_of_nonneg_left (hs.forbidden_hits x u)
    (by positivity : 0 ≤ 6/logN n^8)
  rw [mul_sum] at hh
  rw [← sum_fiberwise_of_maps_to he]
  refine le_trans (sum_le_sum ?_) hh
  intro j _
  by_cases hj : (row S j).Nonempty
  · obtain ⟨e,hm⟩ := hj
    obtain ⟨ha,hb⟩ := mem_filter.mp hm
    have ht := (mem_filter.mp (hS ha)).2
    rw [hb] at ht
    exact (hs.row_le (hS.trans (filter_subset _ _)) j).trans
      (mul_le_mul_of_nonneg_right (h.tall_limit _ _ ht) (hit_nn _ _))
  · change ∑ e ∈ row S j, paid s e ≤ _
    rw [not_nonempty_iff_eq_empty.mp hj,sum_empty]
    exact mul_nonneg (by positivity) (hit_nn _ _)

end
end RandomGrid.Scan.Params
