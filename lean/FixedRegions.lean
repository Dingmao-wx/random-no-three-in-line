import FixedCritical

/-! Moving regions in the fixed-size critical window. -/
namespace Conditioning.Square
open Finset Real Filter Topology RandomGrid Slices
noncomputable section
open scoped Classical
variable {n : ℕ} {d : ℕ → ℝ} {v c : ℝ}

open Conditioning.Factorial Decouple RandomGrid.Scan
variable {μ : ℝ}

theorem avg_antitone {α : Type*} [DecidableEq α] (V : Finset α)
    {p q : ℝ} (hp : 0 ≤ p) (hle : p ≤ q) (hq : q ≤ 1)
    {f : Finset α → ℝ} (hf : Antitone f) : avg q V f ≤ avg p V f := by
  induction V using Finset.induction_on generalizing f with
  | empty => simp [avg,bernWeight]
  | @insert x V hx ih =>
    rw [avg_insert hx,avg_insert hx]
    have h : Antitone (put x f) := fun _ _ hs => hf (insert_subset_insert x hs)
    have he : avg p V (put x f) ≤ avg p V f :=
      avg_mono hp (hle.trans hq) fun _ _ => hf (subset_insert ..)
    refine (add_le_add (mul_le_mul_of_nonneg_left (ih hf) (sub_nonneg.mpr hq))
      (mul_le_mul_of_nonneg_left (ih h) (hp.trans hle))).trans ?_
    linarith only [mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr he)]

theorem scaled_region_le (R : Finset (Point n)) {x y : ℝ}
    (hx : 0 < x) (hle : x ≤ y) (hy : y/n ≤ 1) (hn : 0 < n) :
    x * regionMean R (y/n) ≤ y * regionMean R (x/n) := by
  have hp : 0 < x/n := by positivity
  have ht := div_le_div_of_nonneg_right hle (Nat.cast_nonneg (α := ℝ) n)
  rw [region_mean,region_mean,mul_sum,mul_sum]
  apply sum_le_sum
  intro z _
  rw [← pencil_mean hp,← pencil_mean (hp.trans_le ht),← mul_assoc,← mul_assoc,
    show x*(y/n) = y*(x/n) by ring]
  have := hx.trans_le hle
  exact mul_le_mul_of_nonneg_left (avg_antitone _ hp.le ht hy (pencil_anti z)) (by positivity)

theorem region_shift_bound (R : Finset (Point n)) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hux : x/n ≤ 1) (huy : y/n ≤ 1) (hn : 0 < n) :
    |x * regionMean R (y/n) - y * regionMean R (x/n)| ≤
    |x * gridExpectation n y - y * gridExpectation n x| := by
  have he (z : ℝ) : gridExpectation n z =
      regionMean (univ \ R) (z/n) + regionMean R (z/n) := by
    rw [gridExpectation,region_mean,region_mean,region_mean,sum_sdiff (subset_univ R)]
  rw [he x,he y]
  rcases le_total x y with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr (scaled_region_le R hx h huy hn))]
    refine le_trans ?_ (neg_le_abs _)
    linarith only [scaled_region_le (univ \ R) hx h huy hn]
  · rw [abs_of_nonneg (sub_nonneg.mpr (scaled_region_le R hy h hux hn))]
    refine le_trans ?_ (le_abs_self _)
    linarith only [scaled_region_le (univ \ R) hy h hux hn]

theorem shifted_region (hd : ∀ᶠ n in atTop, 0 ≤ d n)
    (hv : Tendsto (fun n => windowCoord n (d n)) atTop (𝓝 v))
    (R : ∀ n, Finset (Point n))
    (hm : Tendsto (fun n => regionMean (R n) (d n/n)) atTop (𝓝 μ)) (a : ℝ) :
    Tendsto (fun n => regionMean (R n) (shift d a n/n)) atTop (𝓝 μ) := by
  have h := window_parameter hd hv
  have hs := shift_limit h a
  have hp := hs.eventually_const_lt critical_pos
  have he := critical_mean (hp.mono fun _ hi => hi.le) (shift_window hd hv a)
  have ht := ((h.mul he).sub (hs.mul (critical_mean hd hv))).abs
  rw [sub_self,abs_zero] at ht
  have hr : Tendsto (fun n => d n * regionMean (R n) (shift d a n/n) -
      shift d a n * regionMean (R n) (d n/n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    have hu := tendsto_natCast_atTop_atTop (R := ℝ)
    filter_upwards [eventually_gt_atTop 0,h.eventually_const_lt critical_pos,hp,
      (h.div_atTop hu).eventually_lt_const zero_lt_one,
      (hs.div_atTop hu).eventually_lt_const zero_lt_one] with n hn hx hy hux huy
    rw [Real.norm_eq_abs]
    exact region_shift_bound _ hx hy hux.le huy.le hn
  have hh := (hr.add (hs.mul hm)).div h critical_pos.ne'
  rw [zero_add,mul_div_cancel_left₀ _ critical_pos.ne'] at hh
  apply hh.congr'
  filter_upwards [h.eventually_const_lt critical_pos] with n hn
  simp only [Pi.div_apply,sub_add_cancel,mul_div_cancel_left₀ _ hn.ne']

def fixedRegionMean (R : Finset (Point n)) (m : ℕ) :=
  slice univ m (fun s => (Slices.count (triples n) R s:ℝ))

def fixedRegionMass (R : Finset (Point n)) (m : ℕ) :=
  uniformMass univ m (Slices.count (triples n) R)

theorem fixed_region_mean (hd : ∀ᶠ n in atTop, 0 ≤ d n)
    (hv : Tendsto (fun n => windowCoord n (d n)) atTop (𝓝 v))
    (R : ∀ n, Finset (Point n))
    (hm : Tendsto (fun n => regionMean (R n) (d n/n)) atTop (𝓝 μ)) :
    Tendsto (fun n => fixedRegionMean (R n) (sample d n)) atTop (𝓝 μ) := by
  have ha (a : ℝ) : Tendsto (fun n => avg (shift d a n/n) (univ : Finset (Point n))
      (fun s => (Slices.count (triples n) (R n) s:ℝ))) atTop (𝓝 μ) := by
    refine (shifted_region hd hv R hm a).congr' (Eventually.of_forall fun n => ?_)
    unfold regionMean avg Slices.count
    apply sum_congr rfl
    intro s _
    rw [mul_comm]
  exact (grid_bracket critical_pos (window_parameter hd hv)).squeeze
    (fun n => count_deletion (triples n) (R n)) (ha (-2)) (ha 2)

theorem fixed_region_tv (hd : ∀ᶠ n in atTop, 0 ≤ d n)
    (hv : Tendsto (fun n => windowCoord n (d n)) atTop (𝓝 v))
    (R : ∀ n, Finset (Point n))
    (hm : Tendsto (fun n => regionMean (R n) (d n/n)) atTop (𝓝 μ)) :
    Tendsto (fun n => tv (fixedRegionMass (R n) (sample d n))
      (poissonMass μ)) atTop (𝓝 0) := by
  have ha (a : ℝ) (k : ℕ) :
      Tendsto (fun n => independentMass univ (shift d a n/n)
        (Slices.count (triples n) (R n)) k) atTop (𝓝 (poissonMass μ k)) := by
    have hp := (shift_limit (window_parameter hd hv) a).eventually_const_lt critical_pos
    exact regional_poisson (half_pos critical_pos)
      (window_compact (hp.mono fun _ hi => hi.le) (shift_window hd hv a))
      R (shifted_region hd hv R hm a) k
  exact (grid_bracket critical_pos (window_parameter hd hv)).isolate_tv
    triples R (poisson_total _) (ha (-2)) (ha 2)

end
end Conditioning.Square
