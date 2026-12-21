import RandomGrid.GridWeight
import RandomGrid.InverseCount

/-! The uniform error for normalized grid probabilities, and a common
upper bound for sampled and ideal line masses. -/
namespace RandomGrid.Directions
open Real MeasureTheory Finset Filter
noncomputable section

variable {n : ℕ} {δ B K : ℝ} {μ : Measure Box} {f : Plane → ℝ}

theorem count_ge (d : Normal n δ) : n ≤ count d :=
  Nat.le_mul_of_pos_right n ((high_pos d).trans_le (Nat.le_add_right _ _))

theorem count_le {d : Normal n δ} (hh : high d ≤ n) :
    (count d:ℝ) ≤ 2*(n:ℝ)^2 := by
  have he : high d + low d ≤ n*2 := by have := (normal_props d).2.1; omega
  have hu := Nat.mul_le_mul_left n he
  have hh' : (count d:ℝ) ≤ n*((n:ℝ)*2) := by exact_mod_cast hu
  exact hh'.trans_eq (by ring)

theorem ideal_bounds (ht : Admissible (profile f) B K) (hn : 0 < n)
    (d : Normal n δ) {k : ℕ} (hk : k < count d) :
    idealMass f d k ∈ Set.Icc 0 (B/count d) := by
  obtain ⟨ha,hb⟩ := ht.range d.1 _ (slope_range d) _ (location_mem hn d hk)
  exact ⟨div_nonneg ha (by positivity),div_le_div_of_nonneg_right hb (by positivity)⟩

theorem normalization_error {x y M A C u : ℝ}
    (ha : |x-y| ≤ A/u^2) (hc : |M-1| ≤ C/u) (hm : 1/2 ≤ M)
    (hy : y ∈ Set.Icc 0 (B/u)) :
    |x/M-y| ≤ 2*(A+B*C)/u^2 := by
  have hp : 0 < M := by linarith
  have hb : 0 ≤ B/u := hy.1.trans hy.2
  have h : |x-y*M| ≤ (A+B*C)/u^2 := by
    rw [show x-y*M = (x-y)-y*(M-1) by ring]
    refine (abs_sub _ _).trans (add_le_add (d := B/u*(C/u)) ha ?_ |>.trans_eq ?_)
    · rw [abs_mul,abs_of_nonneg hy.1]
      exact mul_le_mul hy.2 hc (abs_nonneg _) hb
    · ring
  rw [div_sub' hp.ne',mul_comm M y,abs_div,abs_of_pos hp]
  rw [div_le_iff₀ hp]
  have hh := mul_le_mul_of_nonneg_left hm ((abs_nonneg _).trans h)
  rw [mul_div_assoc]
  linarith only [hh,h]

theorem Interior.line_estimate [IsProbabilityMeasure μ] (hf : Interior μ f) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n in atTop, ∀ {δ : ℝ} (d : Normal n δ), high d ≤ n →
      ∀ k < count d, |levelMass (weight f) d k - idealMass f d k| ≤ D/(n:ℝ)^2 := by
  obtain ⟨A,ha,hA⟩ := hf.raw_estimate
  obtain ⟨C,hc,hC⟩ := hf.grid_error
  obtain ⟨B,_,ht⟩ := hf.profile_regular
  have hb := ht.bound
  refine ⟨2*(A+B*C),by positivity,?_⟩
  filter_upwards [hf.grid_positive,eventually_ge_atTop 2] with n hm hn
  intro δ d hd k hk
  have hp : 0 < n := by omega
  have hy := ideal_bounds ht hp d hk
  have hu : B/count d ≤ B/(n:ℝ) :=
    div_le_div_of_nonneg_left hb (by positivity) (by exact_mod_cast count_ge d)
  have he : levelMass (weight f) d k = levelMass (rawWeight f) d k/gridMass f n := by
    simp only [levelMass,weight,sum_div]
  rw [he]
  exact normalization_error (hA d hd k hk) (hC n hn) hm ⟨hy.1,hy.2.trans hu⟩

end
end RandomGrid.Directions
