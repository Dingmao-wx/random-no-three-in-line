import RandomGrid.SizeEntropy

/-! Transfer of a size and entropy estimate to the exact layer. -/
namespace RandomGrid.Scan
open Real Filter Topology Coupling Directions
noncomputable section

theorem header_bound {n : ℕ} (hn : 0 < n) (hl : 1 ≤ logN n) :
    log (((grid n).card:ℝ)+1) ≤ 3*logN n := by
  rw [grid_size]
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
  have he : (n:ℝ)^2+1 ≤ 2*(n:ℝ)^2 := by nlinarith
  have hu := log_le_log (by positivity) he
  rw [log_mul (by norm_num) (by positivity),log_pow] at hu
  norm_num at hu
  unfold logN at *
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem Law.count_bound {n k : ℕ} (P : Law (grid n)) (hn : 0 < n)
    (hl : 1 < logN n) (hk : logN n ≤ k)
    (hm : P.mean ≤ (k:ℝ)+2*k/logN n) (hb : P.miss k ≤ 1/logN n) :
    0 < (Z (grid n) k:ℝ) ∧ P.entropy ≤ log (Z (grid n) k:ℝ)+9*k := by
  have hp := zero_lt_one.trans hl
  have hN : 0 < (grid n).card := by simp [grid,Point]; positivity
  have hs := hb.trans_lt ((div_lt_iff₀ hp).mpr (by simpa using hl) : 1/logN n < 1)
  refine ⟨by exact_mod_cast P.hit hs,?_⟩
  have hu := P.entropy_bound hN hs
  have he : log ((grid n).card:ℝ) = 2*logN n := by
    rw [grid_size,log_pow,logN]
    norm_num
  have h₁ : (P.mean-k)*logN n ≤ 2*k := (le_div_iff₀ hp).mp (by linarith)
  have h₂ := mul_le_mul_of_nonneg_right ((le_div_iff₀ hp).mp hb) (Nat.cast_nonneg (α := ℝ) k)
  rw [he] at hu
  linarith [header_bound hn hl.le]

variable {p : ℕ → ℝ} {k : ℕ → ℕ} {x : ℝ}

theorem layer_log_powers (h : Regime p) (hx : 0 < x)
    (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 x)) (a : ℕ) :
    Tendsto (fun n => (k n:ℝ)/logN n^a) atTop atTop := by
  have hh := ((tendsto_exp_div_pow_atTop (a+1)).comp logN_top).const_mul_atTop
    (by positivity : 0 < x/2)
  refine tendsto_atTop_mono' atTop ?_ hh
  filter_upwards [h.scale_lower,logN_top.eventually_gt_atTop 0,
    h.scale_top.eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ),
    hk.eventually_const_lt (half_lt_self hx)] with n hs hl hp hn hu
  have hb := (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ x/2)).trans
    ((lt_div_iff₀ hp).mp hu).le
  have he := div_le_div_of_nonneg_right hb (pow_pos hl a).le
  simp only [Function.comp_apply,logN,exp_log (by positivity : 0 < (n:ℝ)),pow_succ]
  rw [mul_comm (log (n:ℝ)^a),div_mul_eq_div_div,← mul_div_assoc]
  exact he

def EntropyWitness (k : ℕ → ℕ) (w : ∀ n, Point n → ℝ) : Prop :=
  ∃ (A : ℝ) (a : ℕ → ℝ), Tendsto a atTop (𝓝 1) ∧
    ∀ᶠ n in atTop, ∃ P : Law (grid n),
      P.mean ≤ (k n:ℝ)+2*k n/logN n ∧ P.miss (k n) ≤ 1/logN n ∧
      k n*(log ((grid n).card:ℝ)-log (k n:ℝ)) -
        (A*k n+a n*(k n:ℝ)^3*tripleWeight (w n)) ≤ P.entropy

theorem EntropyWitness.count {w : ∀ n, Point n → ℝ} (hw : EntropyWitness k w)
    (h : Regime p) (hx : 0 < x)
    (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 x)) : CountCost k w := by
  obtain ⟨A,a,ha,he⟩ := hw
  refine ⟨A+10,a,ha,?_⟩
  filter_upwards [he,logN_top.eventually_gt_atTop 1,eventually_gt_atTop (0:ℕ),
    h.layer_pos hx hk,(layer_log_powers h hx hk 1).eventually_ge_atTop 1] with n hu hl hn hp ht
  obtain ⟨P,hm,hb,hs⟩ := hu
  rw [pow_one,le_div_iff₀ (zero_lt_one.trans hl),one_mul] at ht
  obtain ⟨hz,hH⟩ := P.count_bound hn hl ht hm hb
  refine ⟨hz,?_⟩
  rw [freeLog,fullCount]
  linarith only [hs,hH,(factorial_slack _ hp).2]

end
end RandomGrid.Scan
