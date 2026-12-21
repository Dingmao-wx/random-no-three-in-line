import RandomGrid.Tuning

/-! Grouping sites at x by their joining direction. This bound
works both for the variance sum and for low-height retirement. -/
namespace RandomGrid.Scan.Params
open Finset Real
noncomputable section
open scoped Classical
variable {n : ℕ} {c : Params n}

theorem sum_directions (c : Params n) (x : Point n) (S : Finset (Point n))
    (D : Finset (Dir n)) (hf : ∀ j ∈ S, joinDir x j ∈ D) (g : Dir n → ℝ) (hg : ∀ d, 0 ≤ g d) :
    ∑ j ∈ S, g (joinDir x j)*c.u j ≤ ∑ d ∈ D, g d*lineLoad c.u d x := by
  rw [← sum_fiberwise_of_maps_to hf]
  apply sum_le_sum
  intro d _
  have hs : S.filter (fun j => joinDir x j = d) ⊆ through d x := by
    intro j hj
    rw [mem_through,← (mem_filter.mp hj).2]
    exact (joined x j).symm
  rw [lineLoad,mul_sum]
  refine le_trans (le_of_eq (sum_congr rfl ?_))
    (sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => mul_nonneg (hg d) (c.nonneg j)))
  intro j hj
  rw [(mem_filter.mp hj).2]

theorem Tuning.load_height (h : c.Tuning) (d : Dir n) (x : Point n) :
    lineLoad c.u d x ≤ 1/(ht d:ℝ) := by
  simpa only [show (2:ℝ)*(1/2) = 1 by norm_num] using
    load_bound (by norm_num : (0:ℝ) ≤ 1/2) h.point d x

theorem Tuning.load_squares (h : c.Tuning) (x : Point n) {H : ℕ} (hh : 0 < H) :
    ∑ d ∈ shortDirs n H, lineLoad c.u d x ^ 2 ≤ 9*(logN H+1) := by
  refine le_trans (sum_le_sum ?_) (harmonic_dirs n H hh)
  intro d _
  simpa only [div_pow,one_pow] using
    pow_le_pow_left₀ (load_nn c.nonneg d x) (h.load_height d x) 2

theorem Tuning.load_sum (h : c.Tuning) (x : Point n) :
    ∑ j, lineLoad c.u (joinDir x j) x*c.u j ≤ 9*(logN n+1) := by
  have hu := h.load_squares x h.pos
  rw [full_short h.pos] at hu
  simp only [sq] at hu
  exact (c.sum_directions x univ univ (fun _ _ => mem_univ _)
    (fun d => lineLoad c.u d x) (fun d => load_nn c.nonneg d x)).trans hu

theorem lineLoad_eq {x y : Point n} {d : Dir n} (he : key d x = key d y)
    (u : Point n → ℝ) : lineLoad u d x = lineLoad u d y := by
  simp only [lineLoad,through,he]

end
end RandomGrid.Scan.Params
