import GridBracket

/-! From the iterated-logarithm coordinate to the exact W window and a uniform gap. -/
namespace SliceLaw
open Real Filter Topology Conditioning.Square
noncomputable section

def centre (u : ℝ) (n : ℕ) : ℝ :=
  √((log (n:ℝ) - iterLog n - log (iterLog n) + u) /
    ((6/π^2)*log (n:ℝ)))

theorem centre_nonneg (u : ℝ) : ∀ᶠ n in atTop, 0 ≤ centre u n :=
  Eventually.of_forall fun _ => Real.sqrt_nonneg _

theorem centre_exact (u : ℝ) : ∀ᶠ n in atTop, windowCoord n (centre u n) = u := by
  have h : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [deep_eventually,h.eventually_ge_atTop (-4*u)] with n hg hv
  have hl : 0 < log (n:ℝ) := by linarith [hg.large]
  have hπ := Real.pi_pos
  have pos : 0 ≤ log (n:ℝ)-iterLog n-log (iterLog n)+u := by
    linarith [hg.slow,hg.slower]
  unfold windowCoord centre
  rw [Real.sq_sqrt (div_nonneg pos (by positivity))]
  unfold iterLog
  field_simp
  ring

theorem centre_limit (u : ℝ) :
    Tendsto (fun n => windowCoord n (centre u n)) atTop (𝓝 u) :=
  tendsto_const_nhds.congr' ((centre_exact u).mono fun _ e => e.symm)

theorem centre_size (u : ℝ) :
    Tendsto (fun n => (sample (centre u) n:ℝ)/n) atTop (𝓝 criticalC) :=
  sample_limit critical_pos (window_parameter (centre_nonneg u) (centre_limit u))

/-- A unit displacement on the n/log n sample scale. -/
theorem centre_move (u : ℝ) :
    Tendsto (fun n => windowCoord n (centre u n + 1 / log (n:ℝ))) atTop
      (𝓝 (u + (6/π^2)*(2*criticalC))) := by
  have h : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h0 : Tendsto (fun n : ℕ => 1 / log (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h
  have ht := window_parameter (centre_nonneg u) (centre_limit u)
  have hh := (centre_limit u).add (((ht.const_mul 2).add h0).const_mul (6/π^2))
  rw [add_zero] at hh
  apply hh.congr'
  filter_upwards [h.eventually_gt_atTop 0] with n hn
  unfold windowCoord
  have := Real.pi_pos
  field_simp
  ring

def earlier (v : ℝ) := v - 1 - (6/π^2)*(2*criticalC)

/-- One earlier fixed size works simultaneously for every larger admissible size. -/
theorem gap_above (v : ℝ) :
    ∀ᶠ n in atTop, ∀ k : ℕ, v ≤ windowCoord n ((k:ℝ)/n) →
      (sample (centre (earlier v)) n:ℝ) + (n:ℝ)/log (n:ℝ) ≤ k := by
  have hm := (centre_move (earlier v)).eventually_lt_const
    (show earlier v + (6/π^2)*(2*criticalC) < v by unfold earlier; linarith)
  filter_upwards [deep_eventually,hm,centre_nonneg (earlier v)] with n hg hn hc k hv
  have nz : (0:ℝ) < n := by exact_mod_cast (show 0 < n by linarith [hg.size])
  have hl : 0 < log (n:ℝ) := by linarith [hg.large]
  have le : centre (earlier v) n + 1/log (n:ℝ) ≤ (k:ℝ)/n := by
    by_contra! bad
    have a := pow_le_pow_left₀ (by positivity) bad.le 2
    have hπ := Real.pi_pos
    have b := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left a (show 0 ≤ (6:ℝ)/π^2 by positivity)) hl.le
    unfold windowCoord at hn hv
    linarith
  have e := (le_div_iff₀ nz).mp le
  have lo : (sample (centre (earlier v)) n:ℝ) ≤ centre (earlier v) n * n :=
    Nat.floor_le (by positivity)
  rw [add_mul,div_mul_eq_mul_div,one_mul] at e
  exact le_trans (add_le_add_right lo _) e

/-- The estimate holds for either positive solution. The paper uses the larger one. -/
theorem coord_from_W {n : ℕ} (hg : DeepGrid n) {W : ℝ} (hw : 0 < W)
    (eq : W = log (log (n:ℝ)*W)) (x : ℝ) :
    (6/π^2)*x^2*log (n:ℝ) - log (n:ℝ) + W - 1 ≤ windowCoord n x := by
  have hl : 0 < log (n:ℝ) := by linarith [hg.large]
  rw [log_mul hl.ne' hw.ne'] at eq
  have l2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have lw := log_le_sub_one_of_pos (by positivity : 0 < W/2)
  rw [log_div hw.ne' (by norm_num)] at lw
  have e : 0 < iterLog n := by linarith [hg.iter]
  have le : W ≤ 2 * iterLog n := by unfold iterLog; linarith
  have l := Real.log_le_log hw le
  rw [log_mul (by norm_num) e.ne'] at l
  unfold iterLog at l
  unfold windowCoord
  linarith

end
end SliceLaw
