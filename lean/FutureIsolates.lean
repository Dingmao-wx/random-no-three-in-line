import LastTail

/-! A second critical cutoff makes the expected number of later births vanish. -/
namespace Conditioning.Square
open Finset Real Filter Topology RandomGrid Slices
noncomputable section
open scoped Classical
variable {n : ℕ} {d : ℕ → ℝ} {v c : ℝ}
open Arrival RandomGrid.Scan Decouple


theorem few_births (hd : ∀ᶠ n in atTop, 0 ≤ d n)
    (hv : Tendsto (fun n => windowCoord n (d n)) atTop (𝓝 v))
    {w ε : ℝ} (hw : v < w) (he : 5*edgeK criticalC * Real.exp (-w) < ε) :
    ∀ᶠ n in atTop, future (triples n) (sample d n) < ε := by
  have hp := window_parameter hd hv
  have h₁ := sample_limit critical_pos hp
  have h₂ := sample_limit critical_pos (time_parameter w)
  have ha := (h₂.sub h₁).mul (scaled_birth hd hv)
  have hb := late_cut_limit.mul (scaled_birth
    (Eventually.of_forall (fun n => show 0 ≤ timeParam w n from Real.sqrt_nonneg _)) (time_coord w))
  have ht := (ha.add hb).add late_zero
  have hc := critical_pos
  rw [sub_self,zero_mul,zero_add,add_zero,show 5*criticalC*
      (edgeK criticalC * Real.exp (-w) / criticalC) =
      5*edgeK criticalC*Real.exp (-w) by field_simp; ring] at ht
  have hu := h₂.eventually_lt late_cut_limit (show criticalC < 5*criticalC by linarith)
  filter_upwards [eventually_gt_atTop 0,sample_valid hc hp,sample_later hd hv hw,
    late_cut_valid,hu,ht.eventually_lt_const he] with n hn hj hm hN hk hz
  have hn' : (0:ℝ) < n := by positivity
  have hh : sample (timeParam w) n ≤ lateCut n := by
    exact_mod_cast ((div_lt_div_iff_of_pos_right hn').mp hk).le
  refine lt_of_le_of_lt (future_bound (triples n) hj.1 hm hh hN.2) ?_
  rw [Nat.cast_sub hm]
  have hcancel (a b : ℝ) : a/n * (n*b) = a*b := by
    rw [← mul_assoc,div_mul_cancel₀ _ hn'.ne']
  rwa [← sub_div,hcancel,hcancel] at hz

theorem future_zero (hd : ∀ᶠ n in atTop, 0 ≤ d n)
    (hv : Tendsto (fun n => windowCoord n (d n)) atTop (𝓝 v)) :
    Tendsto (fun n => future (triples n) (sample d n)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have ht : Tendsto (fun w : ℝ => 5*edgeK criticalC * Real.exp (-w)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul (5*edgeK criticalC)
  obtain ⟨w,hw,hw'⟩ := ((eventually_gt_atTop v).and (ht.eventually_lt_const he)).exists
  filter_upwards [few_births hd hv hw hw'] with n hn
  rwa [Real.dist_eq,sub_zero,abs_of_nonneg (future_nn ..)]

theorem last_before_limit (hd : ∀ᶠ n in atTop, 0 ≤ d n)
    (hv : Tendsto (fun n => windowCoord n (d n)) atTop (𝓝 v)) :
    Tendsto (fun n => before (triples n) (sample d n)) atTop
      (𝓝 (Real.exp (-(edgeK criticalC * Real.exp (-v))))) := by
  have hu := fixed_critical_void hd hv
  have hl := hu.sub (future_zero hd hv)
  rw [sub_zero] at hl
  have hm := sample_valid critical_pos (window_parameter hd hv)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [hm] with n hn
    exact sub_le_comm.mp (visit_gap (triples n) hn.1 hn.2)
  · filter_upwards [hm] with n hn
    exact before_le (triples n) hn.2

end
end Conditioning.Square
