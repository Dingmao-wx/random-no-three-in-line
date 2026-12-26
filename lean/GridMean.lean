import TailRows

/-! Uniform asymptotic for the expected number of Bernoulli isolates on the entire grid. -/
namespace Conditioning.Square
open Finset Real Filter Topology RandomGrid
noncomputable section

variable {n : ℕ} {T c d C ε : ℝ}

theorem turn_scale (d : ℝ) (x : Point n) : siteScale d (turn x) = siteScale d x := by
  rw [siteScale,siteScale,turn_product]

theorem piece_eq {x : Point n} (d : ℝ) (hx : nearLeft x)
    (ht : T ≤ depthScale n x.1.val) : tailPiece T d x = |siteScale d x| := by
  rw [tailPiece,if_pos ⟨hx,ht⟩]

theorem tail_cover {x : Point n} (hx : x ∈ (boundaryBand n T)ᶜ) (d : ℝ) :
    siteScale d x ≤ tailPiece T d x + tailPiece T d (turn x) +
      tailPiece T d (turn (turn x)) + tailPiece T d (turn (turn (turn x))) := by
  rw [mem_compl,mem_band] at hx
  push_neg at hx
  have h₀ := piece_nonneg T d x
  have h₁ := piece_nonneg T d (turn x)
  have h₂ := piece_nonneg T d (turn (turn x))
  have h₃ := piece_nonneg T d (turn (turn (turn x)))
  apply (le_abs_self _).trans
  rcases near_turn x with h|h|h|h
  · rw [piece_eq d h hx.1]
    linarith
  · rw [piece_eq d h hx.2.1,turn_scale]
    linarith
  · rw [piece_eq d h hx.2.2.1,turn_scale,turn_scale]
    linarith
  · rw [piece_eq d h hx.2.2.2,turn_scale,turn_scale,turn_scale]
    linarith

theorem tail_sum (n : ℕ) (T d : ℝ) :
    (∑ x ∈ (boundaryBand n T)ᶜ, siteScale d x) ≤ 4 * ∑ x : Point n, tailPiece T d x := by
  rw [← orbit_sum]
  refine (sum_le_sum (fun _ hx => tail_cover hx d)).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ =>
    add_nonneg (add_nonneg (add_nonneg (piece_nonneg ..) (piece_nonneg ..))
      (piece_nonneg ..)) (piece_nonneg ..))

theorem scaled_region (hn : 0 < n) (R : Finset (Point n)) (d : ℝ) :
    regionMean R (d/n) / meanScale n d =
      d/n * (normalStep n * ∑ x ∈ R, siteScale d x) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  rw [region_mean,meanScale,Real.rpow_sub hp,Real.rpow_one,sum_div,mul_sum,mul_sum]
  apply sum_congr rfl
  intro x _
  unfold siteScale normalStep
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem tail_estimate (hg : DeepGrid n) (hw : normalStep n ≤ 1) (hT : 1 ≤ T)
    (hc : 0 < c) (hd : c ≤ d) (hC : d ≤ C) (hu : d/n ≤ 1/2) :
    regionMean (boundaryBand n T)ᶜ (d/n) / meanScale n d ≤ 24*C*rowCost c C/T := by
  have hn : 0 < n := by linarith [hg.size]
  have hp : 0 < d := hc.trans_le hd
  have ht := zero_lt_one.trans_le hT
  have hw' : 0 < normalStep n := div_pos hg.width (by positivity)
  rw [scaled_region hn]
  calc
    _ ≤ d/n * (normalStep n * (4 * ∑ x : Point n, tailPiece T d x)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (tail_sum ..) hw'.le) (by positivity)
    _ = d/n * (4 * (normalStep n * ∑ x : Point n, tailPiece T d x)) := by ring
    _ ≤ d/n * (4 * ((n:ℝ)*rowCost c C * (6/T))) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (side_sum hg hw hT hc hd hC hu) (by norm_num)) (by positivity)
    _ = 24*d*rowCost c C/T := by field_simp; ring
    _ ≤ _ := by have := rowCost_pos c C; gcongr

theorem tail_uniform (hc : 0 < c) (C : ℝ) (hε : 0 < ε) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ᶠ n : ℕ in atTop, ∀ d ∈ Set.Icc c C, tailRatio n d T < ε := by
  by_cases hC : c ≤ C
  · have hpos : Set.Icc c C ⊆ Set.Ioi 0 := fun _ hd => hc.trans_le hd.1
    obtain ⟨r,hr,hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hC)
      (edgeK_continuous.mono hpos)
    have hk := edgeK_pos (show 0 < r from hpos hr)
    have hlim : Tendsto (fun T : ℝ => 24*C*rowCost c C/T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    obtain ⟨T,hT,ht⟩ := ((eventually_ge_atTop (1:ℝ)).and
      (hlim.eventually_lt_const (mul_pos hε hk))).exists
    have hw : Tendsto normalStep atTop (𝓝 0) := normal_vanish tendsto_id
    have hu : Tendsto (fun n : ℕ => C/n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine ⟨T,zero_le_one.trans hT,?_⟩
    filter_upwards [deep_eventually,hw.eventually_lt_const zero_lt_one,
      hu.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)] with n hg hn hcn d hd
    rw [tailRatio,div_lt_iff₀ (edgeK_pos (hc.trans_le hd.1))]
    have hd' := (div_le_div_of_nonneg_right hd.2 (Nat.cast_nonneg (α := ℝ) n)).trans hcn.le
    exact (tail_estimate hg hn.le hT hc hd.1 hd.2 hd').trans_lt
      (ht.trans_le (mul_le_mul_of_nonneg_left (hmin hd) hε.le))
  · refine ⟨0,le_rfl,Eventually.of_forall fun n d hd => ?_⟩
    exact (hC (hd.1.trans hd.2)).elim

theorem uniform_grid_mean (hc : 0 < c) (C : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ d ∈ Set.Icc c C, |wholeRatio n d / edgeK d - 1| < ε :=
  (mean_iff_tail hc C).mpr (fun _ he => tail_uniform hc C he) ε hε

/-- The full Bernoulli mean in terms of the finite sample space and the manuscript normalizer. -/
theorem bernoulli_isolate_mean (hc : 0 < c) (C : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ d ∈ Set.Icc c C,
      |(∑ S ∈ (univ : Finset (Point n)).powerset,
          ((iso (triples n) S).card:ℝ) * bernWeight univ (d/n) S) /
        (edgeK d * ((n:ℝ)^((1:ℝ)-(6/π^2)*d^2)/(log (n:ℝ)*log (log (n:ℝ))))) - 1| < ε := by
  filter_upwards [uniform_grid_mean hc C hε] with n hn d hd
  have he (u v z : ℝ) : u / v / z = u / (z*v) := by rw [div_eq_mul_inv,div_eq_mul_inv,
    div_eq_mul_inv,mul_inv_rev,mul_assoc]
  simpa only [wholeRatio,regionMean,univ_inter,meanScale,widthScale,he] using hn d hd

end
end Conditioning.Square
