import RandomGrid.HighIteration
import RandomGrid.HighRatio
import RandomGrid.LowTail
import RandomGrid.RetirementReduction

/-! Uniform retirement bound, equation (7), and the unconditional
count input for the two random-grid models. -/
namespace RandomGrid.Scan.Params
open Finset Filter Real Directions
noncomputable section
open scoped Classical
variable {n : ℕ} {c : Params n} {s : State n} {x : Point n}

theorem high_tail :
    ∀ᶠ n : ℕ in atTop, ∀ c : Params n, c.Prepared → ∀ x,
      c.tilted x (fun t => logN n/4 < I x t) ≤ 1/(2*logN n^16) := by
  filter_upwards [iterlog_top.eventually_ge_atTop 1,repetitions_le,
    logN_top.eventually_ge_atTop 200] with n ht hr hl
  intro c h x
  have he := high_iteration h hl (repetitions n) (c.good_empty x)
    (by simp only [union_empty,card_empty,Nat.cast_zero]; linarith)
  refine le_trans ?_ (high_ratio h.log_pos ht)
  have hz : largePart x ∅ ∅ = fun s => if logN n/4 < I x s then s.Z x else 0 := by
    funext s
    simp [largePart,payment]
  simpa only [tilted,hz,price,prod_empty,mul_one] using he

theorem Prepared.retire_cases (h : c.Prepared)
    (hs : c.process.Reach (order n) (initial n) s) (hx : c.T ≤ s.Z x) :
    logN n/4 < c.Y x s ∨ logN n/4 < I x s := by
  by_contra! hn
  have hp := h.log_pos
  have hu : history s x ≤ logN n/2 :=
    ((c.reached_final hs).split_history x).trans (by linarith [hn.1,hn.2])
  have hb : c.β ≤ 1/20 := by
    rw [h.beta]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (h.large.trans
      (le_self_pow₀ (by linarith [h.large]) (by decide)))
  have ht := h.high.trans (log_le_log (zero_lt_one.trans c.threshold) hx)
  have he := (ht.trans (c.equation6 x hs).2).trans
    (mul_le_mul_of_nonneg_left hu (show 0 ≤ 1+2*c.β by linarith [c.beta.1]))
  linarith [mul_le_mul_of_nonneg_right hb hp.le]

theorem retirement : Retirement := by
  filter_upwards [low_tail,high_tail] with n hlo hhi
  intro c h x
  have he := add_le_add (hlo c h.toTuning x) (hhi c h x)
  unfold tilted expect at he ⊢
  rw [← Process.run_add] at he
  refine le_trans (Process.run_mono ?_) (he.trans_eq (by ring))
  intro t ht
  have hz := ((c.reached_final ht).weight_bounds x).1
  by_cases hr : c.T ≤ t.Z x
  · rw [if_pos hr]
    rcases h.retire_cases ht hr with ha|ha <;> rw [if_pos ha] <;> split <;> linarith
  · rw [if_neg hr]
    split_ifs <;> linarith

theorem equation7 :
    ∀ᶠ n : ℕ in atTop, ∀ c : Params n, c.Prepared → ∀ x,
      (1-2/logN n^16)*c.u x ≤ c.expect (fun t => hit t x) ∧
      c.expect (fun t => hit t x) = c.expect (fun t => t.trial x) ∧
      c.expect (fun t => hit t x) ≤ c.u x := by
  filter_upwards [retirement.first] with n h
  exact fun c hc x => ⟨(h c hc x).1,c.expected_hit x,(h c hc x).2⟩

theorem counts : CountInputs gamma := retirement.counts

end
end RandomGrid.Scan.Params
