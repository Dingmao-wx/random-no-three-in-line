import RandomGrid.PaperMain
import RandomGrid.FixedLDP
import RandomGrid.BernLDP

/-! Theorem 2 in both sampling models, stated as logarithmic limits.
Zero-th powers use the indicator of a nonempty layer. -/
namespace RandomGrid.Paper
open Filter Topology Real Coupling Directions Scan.Params
noncomputable section
variable {p : ℕ → ℝ} {b k : ℕ → ℕ} {s q : ℝ}

theorem large_deviations (h : Regime p) :
    GoodLDP (maximumLaw p) (speed p) gamma (threshold gamma) ∧
    ∀ b, FixedSize p b → GoodLDP (fixedMaximumLaw p b) (speed p) gamma (threshold gamma) :=
  ⟨counts.ldp gamma_pos h,fun _ hf => counts.fixed_ldp gamma_pos hf h⟩

def MomentLimit (p : ℕ → ℝ) (k : ℕ → ℕ) (q a : ℝ) : Prop :=
  ((∀ᶠ n in atTop, 0 < countMoment p k q n) ∧
    Tendsto (fun n => log (countMoment p k q n)/speed p n) atTop (𝓝 a)) ∧
  ∀ b, FixedSize p b → (∀ᶠ n in atTop, 0 < fixedMoment b k q n) ∧
    Tendsto (fun n => log (fixedMoment b k q n)/speed p n) atTop (𝓝 a)

theorem small_moments (h : Regime p) (hs : 0 < s)
    (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 s))
    (hq : 0 ≤ q) (hq' : q ≤ 1) :
    MomentLimit p k q (min (q*rate gamma s) (rate gamma s)) :=
  ⟨(counts.small_rate gamma_pos.le h hs hk hq hq').log_limit h.speed_top,
    fun _ hf => (counts.fixed_small_rate gamma_pos.le hf h hs hk hq hq').log_limit h.speed_top⟩

theorem noncritical (hs : 0 < s) (ht : s ≠ threshold gamma) : gamma*s^2 ≠ 1 := by
  rcases lt_or_gt_of_ne ht with ha|ha
  · exact (subcritical hs ha).ne
  · exact (supercritical ha).ne'

theorem large_moments (h : Regime p) (hs : 0 < s) (ht : s ≠ threshold gamma)
    (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 s)) :
    ∀ᶠ q : ℝ in 𝓝[>] 1,
      (∀ᶠ n in atTop, 0 < countMoment p k q n) ∧
      Tendsto (fun n => log (countMoment p k q n)/speed p n) atTop
        (𝓝 (max (q*rate gamma s) (rate gamma s))) := by
  filter_upwards [counts.large_rate gamma_pos.le h hs hk (noncritical hs ht)] with q hq
  exact hq.log_limit h.speed_top

theorem fixed_large_moments (h : Regime p) (hf : FixedSize p b) (hs : 0 < s)
    (ht : s ≠ threshold gamma)
    (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 s)) :
    ∀ᶠ q : ℝ in 𝓝[>] 1,
      (∀ᶠ n in atTop, 0 < fixedMoment b k q n) ∧
      Tendsto (fun n => log (fixedMoment b k q n)/speed p n) atTop
        (𝓝 (max (q*rate gamma s) (rate gamma s))) := by
  filter_upwards [counts.fixed_large_rate gamma_pos.le hf h hs hk (noncritical hs ht)] with q hq
  exact hq.log_limit h.speed_top

end
end RandomGrid.Paper
