import GridSlicePowers
import GridSliceCentre
import SliceGrid

/-! A uniform estimate from one fixed lower critical coordinate to the full board. -/
namespace SliceLaw
open Finset Real Filter Topology Conditioning Conditioning.Square RandomGrid
noncomputable section

theorem reciprocal_gap {n k d q : ℕ} (hn : 0 < (n:ℝ)) (hl : 0 < log (n:ℝ))
    (hd : (n:ℝ)/log (n:ℝ) ≤ d) (hg : (d:ℝ) + (n:ℝ)/log (n:ℝ) ≤ k) :
    (↑(k+q) : ℝ) / ((d:ℝ) * ↑(k+q-d)) ≤ 2 * (log (n:ℝ)/n) := by
  have e := div_pos hn hl
  have a : 0 < (d:ℝ) := e.trans_le hd
  have b : (d:ℝ) ≤ k := by linarith
  have c : d ≤ k+q := (show d ≤ k by exact_mod_cast b).trans (Nat.le_add_right _ _)
  have he : (n:ℝ)/log (n:ℝ) ≤ ↑(k+q-d) := by
    rw [Nat.cast_sub c,Nat.cast_add]
    linarith [Nat.cast_nonneg (α := ℝ) q]
  have f : 0 < (↑(k+q-d) : ℝ) := e.trans_le he
  have first := one_div_le_one_div_of_le e hd
  have second := one_div_le_one_div_of_le e he
  rw [one_div_div] at first second
  have id : (↑(k+q) : ℝ) / ((d:ℝ) * ↑(k+q-d)) =
      1/(d:ℝ) + 1/(↑(k+q-d) : ℝ) := by
    have z (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
        (x+y)/(x*y) = 1/x+1/y := by field_simp; ring
    have sum : (↑(k+q) : ℝ) = d + (↑(k+q-d) : ℝ) := by rw [Nat.cast_sub c]; ring
    exact (congrArg (fun x : ℝ => x / ((d:ℝ)*↑(k+q-d))) sum).trans (z _ _ a f)
  rw [id]
  linarith

def tailConstant (q : ℕ) (u : ℝ) := constant 2 q * (2:ℝ)^q * momentCap q (earlier u)

theorem tail_constant_pos {q : ℕ} (hq : 0 < q) (v : ℝ) : 0 < tailConstant q v := by
  have he := edgeK_pos critical_pos
  unfold tailConstant constant momentCap
  positivity

/-- No upper bound on the window coordinate is imposed. -/
theorem above_window (v : ℝ) {q : ℕ} (hq : 0 < q) :
    ∀ᶠ n in atTop, ∀ k : ℕ, k+q ≤ n^2 → v ≤ windowCoord n ((k:ℝ)/n) →
      variation univ (iso (triples n)) q k ≤ tailConstant q v * (log (n:ℝ)/n)^q := by
  let u := earlier v
  let d := sample (centre u)
  have size := (centre_size u).eventually_const_lt
    (show criticalC/2 < criticalC by linarith [critical_pos])
  have h : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have small : Tendsto (fun n : ℕ => 1/log (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h
  have powers := grid_power_bound (centre_nonneg u) (centre_limit u) hq
  filter_upwards [gap_above v,h.eventually_gt_atTop 0,eventually_gt_atTop 0,
    size,small.eventually_lt_const (half_pos critical_pos),powers] with n gap hl hn hd hs bound k hk hv
  have nz : 0 < (n:ℝ) := by positivity
  have earlier_size : (n:ℝ)/log (n:ℝ) ≤ d n := by
    have b := (le_div_iff₀ nz).mp (hs.le.trans hd.le)
    rwa [div_mul_eq_mul_div,one_mul] at b
  have pos := div_pos nz hl
  have dp : 0 < d n := by exact_mod_cast pos.trans_le earlier_size
  have g : (d n:ℝ) + (n:ℝ)/log (n:ℝ) ≤ k := gap k hv
  have dk : d n ≤ k := by exact_mod_cast (show (d n:ℝ) ≤ k by linarith)
  have t := grid_bound n hq dp dk hk
  have b := reciprocal_gap (q := q) nz hl earlier_size g
  have nn : 0 ≤ gridPower q n (d n) := by unfold gridPower avg; positivity
  have cc : 0 ≤ constant 2 q := by unfold constant; positivity
  refine t.trans ((mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) b q) cc) bound
    nn (by positivity)).trans ?_)
  unfold tailConstant
  change constant 2 q * (2*(log (n:ℝ)/n))^q * momentCap q (earlier v) ≤ _
  rw [mul_pow]
  exact le_of_eq (by ring)

/-- The paper's exact implicit coordinate W = log (W log n). -/
theorem grid_tail (v : ℝ) {q : ℕ} (hq : 0 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ W : ℝ, 0 < W → W = log (log (n:ℝ)*W) →
      ∀ k : ℕ, k+q ≤ n^2 →
      v ≤ (6/π^2)*((k:ℝ)/n)^2*log (n:ℝ) - log (n:ℝ) + W →
      (∑ T : Finset (Point n), |(fwdDiff 1)^[q] (atom univ (iso (triples n)) T) k|) ≤
        C * (log (n:ℝ)/n)^q := by
  refine ⟨tailConstant q (v-1),tail_constant_pos hq _,?_⟩
  filter_upwards [above_window (v-1) hq,deep_eventually] with n h hg W hw eq k hk hv
  have e := coord_from_W hg hw eq ((k:ℝ)/n)
  simpa only [variation,delta_eq] using h k hk (by linarith)

end
end SliceLaw
