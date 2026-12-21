import RandomGrid.TraceCode

/-! Finite coding bound for erased traces via a Kraft subprobability. -/
namespace RandomGrid.Tagged
open Finset Real PrefixLaw
noncomputable section
variable {V : Type*} [DecidableEq V] {D : Finset V} {F : Finset (Finset V)}
    {r k : ℕ} {q : ℝ}
abbrev Trace (V : Type*) := List (Option (V × Bool))

theorem trace_expect {s : Finset (V × Bool)} (L : PrefixLaw s k) (f : Trace V → ℝ) :
    L.expect k (fun a => f (trace a)) =
      ∑ t ∈ (words s k).image trace, L.traceMass isRed k t * f t := by
  let T := (words s k).image trace
  have hh := sum_fiberwise_of_maps_to (g := trace) (t := T)
    (s := words s k) (fun a ha => mem_image_of_mem _ ha) (fun a => L.mass a * f (trace a))
  rw [PrefixLaw.expect,← hh]
  apply sum_congr rfl
  intro t _
  rw [traceMass,← sum_filter,sum_mul]
  apply sum_congr rfl
  intro a ha
  rw [(mem_filter.mp ha).2]

theorem trace_coding {s : Finset (V × Bool)} (L : PrefixLaw s k) (u : Trace V → ℝ)
    (hn : ∀ t, 0 ≤ u t) (hs : ∀ a ∈ words s k, 0 < L.mass a → 0 < u (trace a))
    (ht : ∑ t ∈ (words s k).image trace, u t ≤ 1) :
    L.redCost isRed ≤ L.expect k (fun a => -log (u (trace a))) := by
  let T := (words s k).image trace
  let w := L.traceMass isRed k
  have hw : ∑ t ∈ T, w t = 1 := by
    simpa only [mul_one] using ((trace_expect L (fun _ => 1)).symm.trans (L.expect_const le_rfl 1))
  have hu (t : Trace V) (hz : u t = 0) : w t = 0 := by
    unfold w traceMass
    apply sum_eq_zero
    intro a ha
    split
    next he =>
      rcases (L.nn a).eq_or_lt with h|h
      · exact h.symm
      · exact False.elim ((hs a ha h).ne' ((congrArg u he).trans hz))
    next => rfl
  have hd : (∑ t ∈ T, w t * (-log (w t))) ≤ ∑ t ∈ T, w t * (-log (u t)) := by
    have hp : ∀ t ∈ T, w t * (-log (w t)) ≤ w t * (-log (u t)) - w t + u t := by
      intro t _
      have hn' : 0 ≤ w t := L.trace_nn _ _ _
      rcases hn'.eq_or_lt with h|h
      · simpa [← h] using hn t
      have hh := D_nonneg hn' (hn t) (hu t)
      rw [D, log_div h.ne' (fun he => h.ne' (hu t he))] at hh
      linarith
    have hb := sum_le_sum hp
    rw [sum_add_distrib,sum_sub_distrib,hw] at hb
    change ∑ t ∈ T, u t ≤ 1 at ht
    linarith
  exact (trace_expect L (fun t => -log (w t))).le.trans
    (hd.trans (trace_expect L (fun t => -log (u t))).ge)

def codeMass (D : Finset V) (F : Finset (Finset V)) (r k : ℕ) (q : ℝ) (t : Trace V) :=
  ∑ C ∈ D.powersetCard r, if t ∈ traces F C then coreLaw D F r q C / (k:ℝ)^r else 0

theorem code_term_nn (hs : 0 < overlapSum D F r q) (k : ℕ) (C : Finset V) (t : Trace V) :
    0 ≤ if t ∈ traces F C then coreLaw D F r q C / (k:ℝ)^r else 0 := by
  split
  · unfold coreLaw mass; positivity
  · exact le_rfl

theorem kraft (hk : ∀ X ∈ F, X.card = k) (hk' : 0 < k)
    (hs : 0 < overlapSum D F r q) (T : Finset (Trace V)) :
    ∑ t ∈ T, codeMass D F r k q t ≤ 1 := by
  unfold codeMass
  rw [sum_comm,← normalized hs]
  apply sum_le_sum
  intro C hc
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hle : (T.filter fun t => t ∈ traces F C).card ≤ k^r := by
    have hh := trace_card hk hk' C
    rw [(mem_powersetCard.mp hc).2] at hh
    exact (card_le_card (fun _ ht => (mem_filter.mp ht).2)).trans hh
  have hn : (0:ℝ) ≤ coreLaw D F r q C := by unfold coreLaw mass; positivity
  have hp : (0:ℝ) < (k:ℝ)^r := by positivity
  rw [← mul_div_assoc,div_le_iff₀ hp,mul_comm (coreLaw D F r q C)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hn

end
end RandomGrid.Tagged
