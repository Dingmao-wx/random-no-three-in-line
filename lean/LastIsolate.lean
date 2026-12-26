import FutureIsolates
import NestedIsolates

/-! Distribution of the last occurrence in the uniform random ordering. -/
namespace Conditioning.Square
open Finset Real Filter Topology RandomGrid Slices
noncomputable section
open scoped Classical
variable {n : ℕ} {d : ℕ → ℝ} {v c : ℝ}
open Arrival RandomGrid.Scan Decouple


/-- CDF of the centered coordinate of the last nonempty isolate set. -/
def lastCDF (n : ℕ) (v : ℝ) :=
  expect (fun σ : Ranking (Point n) =>
    if windowCoord n ((lastVisit (triples n) σ:ℝ)/n) ≤ v then (1:ℝ) else 0)

theorem lastCDF_count (n : ℕ) (v : ℝ) :
    lastCDF n v =
      (((univ : Finset (Ranking (Point n))).filter (fun σ =>
        windowCoord n ((lastVisit (triples n) σ:ℝ)/n) ≤ v)).card:ℝ) /
          Fintype.card (Ranking (Point n)) := by
  rw [lastCDF,Arrival.expect,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem coord_cut (v : ℝ) :
    ∀ᶠ n in atTop, ∀ j : ℕ,
      (windowCoord n ((j:ℝ)/n) ≤ v ↔ j ≤ sample (timeParam v) n) := by
  filter_upwards [deep_eventually,time_exact v,eventually_gt_atTop 0] with n hg he hn j
  have hx : 0 ≤ timeParam v n := Real.sqrt_nonneg _
  have h := coord_strict hg hx (show 0 ≤ (j:ℝ)/n by positivity)
  rw [he] at h
  rw [← not_lt,h,not_lt,div_le_iff₀ (by positivity),sample,Nat.le_floor_iff (by positivity)]

theorem lastCDF_eq (v : ℝ) :
    ∀ᶠ n in atTop, lastCDF n v = before (triples n) (sample (timeParam v) n + 1) := by
  filter_upwards [coord_cut v] with n hn
  unfold lastCDF before
  simp only [hn,Nat.lt_succ_iff]

theorem before_mono {α : Type*} [Fintype α] [DecidableEq α]
    (H : Finset (Finset α)) {i j : ℕ} (h : i ≤ j) : before H i ≤ before H j := by
  apply expect_mono
  intro σ
  split
  · rename_i ht
    rw [if_pos (ht.trans_le h)]
  · split <;> norm_num

theorem next_cut (hn : 0 < n) (v : ℝ) :
    sample (timeParam v) n + 1 ≤ sample (shift (timeParam v) 2) n := by
  have hx : 0 ≤ timeParam v n := Real.sqrt_nonneg _
  unfold sample
  apply Nat.le_floor
  rw [Nat.cast_add,Nat.cast_one,shift]
  linarith only [Nat.floor_le (show 0 ≤ timeParam v n * n by positivity),radius_size hn]

/-- The last-occurrence theorem, at every real CDF argument. -/
theorem last_isolate (v : ℝ) :
    Tendsto (fun n => lastCDF n v) atTop
      (𝓝 (Real.exp (-(edgeK criticalC * Real.exp (-v))))) := by
  have hd : ∀ᶠ n in atTop, 0 ≤ timeParam v n :=
    Eventually.of_forall fun _ => Real.sqrt_nonneg _
  have hu := ((shift_limit (time_parameter v) 2).eventually_const_lt critical_pos).mono
    fun _ h => h.le
  have hl := last_before_limit hd (time_coord v)
  have hr := last_before_limit hu (shift_window hd (time_coord v) 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hr ?_ ?_
  · filter_upwards [lastCDF_eq v] with n he
    rw [he]
    exact before_mono _ (Nat.le_succ _)
  · filter_upwards [lastCDF_eq v,eventually_gt_atTop 0] with n he hn
    rw [he]
    exact before_mono _ (next_cut hn v)

/-- With high probability every isolate present at a later time was
already isolated at every intermediate time after the critical cutoff. -/
theorem nested_after_window (hd : ∀ᶠ n in atTop, 0 ≤ d n)
    (hv : Tendsto (fun n => windowCoord n (d n)) atTop (𝓝 v)) :
    Tendsto (fun n => failure (triples n) (sample d n)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (future_zero hd hv)
    (Eventually.of_forall fun n => (failure_bound (triples n) (sample d n)).1)
    (Eventually.of_forall fun n => (failure_bound (triples n) (sample d n)).2)

end
end Conditioning.Square
