import GridBracket
import SlicePowerTransfer

/-! All fixed moments of the actual fixed-size isolate count are bounded
    at each convergent coordinate in the extinction window. -/
namespace SliceLaw
open Finset Real Filter Topology Conditioning Conditioning.Square RandomGrid
noncomputable section

def gridPower (q n m : ℕ) : ℝ :=
  avg (univ : Finset (Point n)) m (fun S => ((iso (triples n) S).card : ℝ)^q)

theorem isolate_deletion (n : ℕ) :
    Slices.Deletion (fun S => ((iso (triples n) S).card : ℝ)) := by
  simpa only [Slices.count,univ_inter] using Slices.count_deletion (triples n) univ

theorem bernoulli_power {n q : ℕ} {p : ℝ} (hq : 0 < q) (hp : 0 ≤ p) (hu : p ≤ 1) :
    Decouple.avg p univ (fun S => ((iso (triples n) S).card : ℝ)^q) ≤
      (q:ℝ)^q * (1+regionMoment (univ : Finset (Point n)) p q) := by
  let f (S : Finset (Point n)) := ((iso (triples n) S).card.descFactorial q:ℝ)
  have eq : Decouple.avg p univ f = regionMoment (univ : Finset (Point n)) p q := by
    unfold Decouple.avg regionMoment
    apply sum_congr rfl
    intro S _
    rw [univ_inter,mul_comm]
  have step : Decouple.avg p univ (fun S => ((iso (triples n) S).card : ℝ)^q) ≤
      Decouple.avg p univ (fun S => (q:ℝ)^q * 1 + (q:ℝ)^q * f S) := by
    apply Decouple.avg_mono hp hu
    intro S _
    rw [← mul_add]
    exact power_factorial _ hq
  rw [Decouple.avg_linear,Decouple.avg_const,eq,← mul_add] at step
  exact step

def momentCap (q : ℕ) (v : ℝ) :=
  (2:ℝ)^q * ((q:ℝ)^q * (1+((edgeK criticalC * exp (-v))^q+1)))

theorem grid_power_bound {d : ℕ → ℝ} {v : ℝ}
    (hd : ∀ᶠ n in atTop, 0 ≤ d n)
    (hv : Tendsto (fun n => windowCoord n (d n)) atTop (𝓝 v))
    {q : ℕ} (hq : 0 < q) :
    ∀ᶠ n in atTop, gridPower q n (sample d n) ≤ momentCap q v := by
  have h := window_parameter hd hv
  have hb := grid_bracket critical_pos h
  have hs := shift_window hd hv (-2)
  have nn := ((shift_limit h (-2)).eventually_const_lt critical_pos).mono
    (fun _ hi => hi.le)
  have lim := regional_moments (half_pos critical_pos) (window_compact nn hs)
    (fun _ => univ) (critical_mean nn hs) q
  filter_upwards [bracket_transfer hb isolate_deletion hq,hb.valid,
    lim.eventually_lt_const (lt_add_one _)] with n transfer ok bound
  obtain ⟨_,_,_,hp,_,_,_⟩ := ok
  refine transfer.trans (mul_le_mul_of_nonneg_left
    ((bernoulli_power hq hp.1 hp.2).trans ?_) (by positivity))
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl bound.le) (by positivity)

end
end SliceLaw
