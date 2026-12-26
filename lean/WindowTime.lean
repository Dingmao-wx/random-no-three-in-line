import FixedRegions
import LateBirth

/-! Inverting the window coordinate and scaling the birth rate at a cutoff. -/
namespace Conditioning.Square
open Finset Real Filter Topology RandomGrid Slices
noncomputable section
open scoped Classical
variable {n : ℕ} {d : ℕ → ℝ} {v c : ℝ}
open Arrival RandomGrid.Scan Decouple


def timeSquare (v : ℝ) (n : ℕ) :=
  (v + log (n:ℝ) - log (log (n:ℝ)) - log (log (log (n:ℝ)))) / ((6/π^2)*log (n:ℝ))

def timeParam (v : ℝ) (n : ℕ) := Real.sqrt (timeSquare v n)

theorem time_square_limit (v : ℝ) :
    Tendsto (timeSquare v) atTop (𝓝 (1/(6/π^2))) := by
  have h : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hh := tendsto_log_atTop.comp h
  have h₀ := log_small h
  have h₁ := (log_small hh).mul h₀
  have hv : Tendsto (fun _ : ℕ => v) atTop (𝓝 v) := tendsto_const_nhds
  have he := (((((hv.div_atTop h).add_const 1).sub h₀).sub h₁).div_const (6/π^2))
  rw [zero_add,mul_zero,sub_zero,sub_zero] at he
  apply he.congr'
  filter_upwards [deep_eventually] with n hg
  have hl : 0 < log (n:ℝ) := by linarith [hg.large]
  have hl' : 0 < log (log (n:ℝ)) := show 0 < iterLog n by linarith [hg.iter]
  simp only [Function.comp_apply,timeSquare]
  have := Real.pi_pos
  field_simp
  left; ring

theorem time_parameter (v : ℝ) : Tendsto (timeParam v) atTop (𝓝 criticalC) :=
  (time_square_limit v).sqrt

theorem time_exact (v : ℝ) :
    ∀ᶠ n in atTop, windowCoord n (timeParam v n) = v := by
  have ht : 0 < 1/(6/π^2) := by have := Real.pi_pos; positivity
  filter_upwards [deep_eventually,(time_square_limit v).eventually_const_lt ht] with n hg hn
  have hl : 0 < log (n:ℝ) := by linarith [hg.large]
  rw [windowCoord,timeParam,Real.sq_sqrt hn.le,timeSquare]
  have := Real.pi_pos
  field_simp
  ring

theorem time_coord (v : ℝ) :
    Tendsto (fun n => windowCoord n (timeParam v n)) atTop (𝓝 v) :=
  tendsto_const_nhds.congr' ((time_exact v).mono fun _ hi => hi.symm)

theorem coord_strict (hg : DeepGrid n) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    windowCoord n x < windowCoord n y ↔ x < y := by
  have ha : 0 < 6/π^2 := by have := Real.pi_pos; positivity
  have hl : 0 < log (n:ℝ) := by linarith [hg.large]
  simp only [windowCoord,add_lt_add_iff_right,sub_lt_sub_iff_right]
  constructor
  · intro h
    have he := lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_right h hl.le) ha.le
    nlinarith
  · intro h
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (by nlinarith) ha) hl

theorem sample_valid (hc : 0 < c) (h : Tendsto d atTop (𝓝 c)) :
    ∀ᶠ n in atTop, 0 < sample d n ∧ sample d n ≤ Fintype.card (Point n) := by
  filter_upwards [(grid_bracket hc h).valid] with n hn
  exact ⟨hn.1,by simpa only [card_univ] using hn.2.1⟩

theorem scaled_birth (hd : ∀ᶠ n in atTop, 0 ≤ d n)
    (hv : Tendsto (fun n => windowCoord n (d n)) atTop (𝓝 v)) :
    Tendsto (fun n : ℕ => (n:ℝ)*Arrival.rate (triples n) (sample d n)) atTop
      (𝓝 (edgeK criticalC * Real.exp (-v) / criticalC)) := by
  have hs := sample_limit critical_pos (window_parameter hd hv)
  have ht := (fixed_critical_mean hd hv).div hs critical_pos.ne'
  apply ht.congr'
  refine Eventually.of_forall fun n => ?_
  simp only [Pi.div_apply,div_div_eq_mul_div,Arrival.rate,fixedExpectation]
  ring

theorem sample_later (hd : ∀ᶠ n in atTop, 0 ≤ d n)
    (hv : Tendsto (fun n => windowCoord n (d n)) atTop (𝓝 v)) {w : ℝ} (hw : v < w) :
    ∀ᶠ n in atTop, sample d n ≤ sample (timeParam w) n := by
  filter_upwards [deep_eventually,hd,hv.eventually_lt_const hw,time_exact w] with n hg hn ha he
  have h := (coord_strict hg hn (show 0 ≤ timeParam w n from Real.sqrt_nonneg _)).mp
    (ha.trans_eq he.symm)
  exact Nat.floor_mono (mul_le_mul_of_nonneg_right h.le (by positivity))

end
end Conditioning.Square
