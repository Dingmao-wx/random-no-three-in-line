import RandomGrid.ExplicitUpper
import RandomGrid.FixedTail

/-! Exponential upper tails above π/√2 in either sampling model. -/
namespace RandomGrid.Directions
open Real Finset Coupling Filter Topology
noncomputable section

variable {p : ℕ → ℝ} {k b : ℕ → ℕ} {x : ℝ}

theorem explicit_tail (h : Regime p) (hx : 0 < x)
    (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 x)) :
    UpperRate (speed p) (tailProb p k) (x - 2/π^2*x^3) := by
  intro ε he
  filter_upwards [explicit_mean h hx hk ε he,h.valid] with n hn hp
  refine le_trans ?_ hn
  unfold tailProb hitProb layerMoment
  apply sum_le_sum
  intro R _
  apply mul_le_mul_of_nonneg_left _ (bern_nonneg hp.1.le hp.2 _ _)
  rw [Real.rpow_one]
  split
  next hm =>
    have hz := (hit_iff R (k n)).mpr hm
    exact_mod_cast (show 1 ≤ Z R (k n) by omega)
  next => exact Nat.cast_nonneg _

theorem explicit_fixed_tail (h : Regime p) (hf : FixedSize p b) (hx : 0 < x)
    (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 x)) :
    UpperRate (speed p) (fixedTail b k) (x - 2/π^2*x^3) := by
  have hm := explicit_mean h hx hk
  rw [mean_eq_weighted] at hm
  rw [← fixedMoment_zero]
  intro ε he
  filter_upwards [hm ε he,hf.mean_bounds h hk] with n hn hu
  refine le_trans ?_ (hu.2.trans hn)
  unfold fixedMoment fixedAvg fixedMean
  apply sum_le_sum
  intro W _
  apply mul_le_mul_of_nonneg_left _ (by unfold fixed; positivity)
  simp only [momentValue_zero]
  split
  next hpos => exact_mod_cast (show 1 ≤ Z W (k n) from hpos)
  next => exact Nat.cast_nonneg _

theorem explicit_negative (hx : π/√2 < x) : x - 2/π^2*x^3 < 0 := by
  have hπ := pi_pos
  have hp : 0 < x := (by positivity : (0:ℝ)<π/√2).trans hx
  have h₁ := pow_lt_pow_left₀ hx (by positivity) (by norm_num : (2:ℕ) ≠ 0)
  rw [div_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at h₁
  rw [sub_neg,div_mul_eq_mul_div,lt_div_iff₀ (by positivity)]
  linarith only [mul_lt_mul_of_pos_right h₁ hp]

theorem explicit_decay (h : Regime p) (hf : FixedSize p b) (hx : π/√2 < x)
    (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 x)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, tailProb p k n ≤ exp (-c * speed p n) ∧
      fixedTail b k n ≤ exp (-c * speed p n) := by
  have hp : 0 < x := (by positivity : (0:ℝ)<π/√2).trans hx
  let c := -(x - 2/π^2*x^3)/2
  have hc : 0 < c := by unfold c; linarith [explicit_negative hx]
  have he : x - 2/π^2*x^3 + c = -c := by unfold c; ring
  refine ⟨c,hc,?_⟩
  filter_upwards [explicit_tail h hp hk c hc,explicit_fixed_tail h hf hp hk c hc] with n h₁ h₂
  rw [he] at h₁ h₂
  exact ⟨h₁,h₂⟩

end
end RandomGrid.Directions
