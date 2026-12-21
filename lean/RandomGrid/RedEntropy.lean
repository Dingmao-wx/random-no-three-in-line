import RandomGrid.Chain

/-! Erase the blue sites to a single blank. The bound uses a predictive
probability assigned to each red site and a common blank probability.
It therefore works even if the predictor uses only the erased history. -/
namespace RandomGrid.Tagged
open Real Finset
noncomputable section
variable {ι : Type*}

def redPart (red : ι → Prop) [DecidablePred red] (p : ι → ℝ) (x : ι) :=
  if red x then entropyTerm (p x) else 0

theorem red_local (red : ι → Prop) [DecidablePred red] (p u : ι → ℝ) (v : ℝ)
    (x : ι) (hp : 0 ≤ p x) (hu : 0 ≤ u x) (hv : 0 ≤ v)
    (hs : 0 < p x → 0 < u x) (hblank : ¬red x → u x = v) :
    redPart red p x ≤ p x * (-log (u x)) +
      ((if red x then u x else 0) + v*p x - p x) := by
  by_cases hr : red x
  · rw [redPart,if_pos hr,if_pos hr]
    rcases hp.eq_or_lt with he|he
    · simpa [entropyTerm,← he] using hu
    have hh := D_nonneg hp hu (fun hz => False.elim ((hs he).ne' hz))
    rw [D,log_div he.ne' (hs he).ne'] at hh
    unfold entropyTerm
    linarith [mul_nonneg hv hp]
  · rw [redPart,if_neg hr,if_neg hr]
    rcases hp.eq_or_lt with he|he
    · simp [← he]
    have hh := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (hs he)) hp
    rw [hblank hr] at hh ⊢
    linarith

theorem red_predict (s : Finset ι) (red : ι → Prop) [DecidablePred red]
    (p u : ι → ℝ) (v : ℝ) (hp : ∀ x ∈ s, 0 ≤ p x) (ht : ∑ x ∈ s, p x = 1)
    (hu : ∀ x ∈ s, 0 ≤ u x) (hv : 0 ≤ v)
    (hs : ∀ x ∈ s, 0 < p x → 0 < u x) (hblank : ∀ x ∈ s, ¬red x → u x = v)
    (hm : (∑ x ∈ s, if red x then u x else 0) + v ≤ 1) :
    (∑ x ∈ s, redPart red p x) ≤ ∑ x ∈ s, p x * (-log (u x)) := by
  refine (sum_le_sum (fun x hx => red_local red p u v x (hp x hx) (hu x hx) hv
    (hs x hx) (hblank x hx))).trans ?_
  rw [sum_add_distrib,sum_sub_distrib,sum_add_distrib,← mul_sum,ht,mul_one]
  exact add_le_of_nonpos_right (sub_nonpos.mpr hm)

namespace PrefixLaw
variable [DecidableEq ι] {s : Finset ι} {k : ℕ} (L : PrefixLaw s k)

structure Erasure (red : ι → Prop) [DecidablePred red] where
  mass : List ι → ℝ
  blank : List ι → ℝ
  root : mass [] = 1
  nn : ∀ a, 0 ≤ mass a
  bn : ∀ a, 0 ≤ blank a
  support : ∀ i ≤ k, ∀ a ∈ words s i, 0 < L.mass a → 0 < mass a
  erase : ∀ i < k, ∀ a ∈ words s i, ∀ x ∈ s, ¬red x → mass (x::a) = blank a
  sum : ∀ i < k, ∀ a ∈ words s i,
    (∑ x ∈ s, if red x then mass (x::a) else 0) + blank a ≤ mass a

variable {red : ι → Prop} [DecidablePred red] (E : L.Erasure red)

include E in
theorem red_step {i : ℕ} (hi : i < k) :
    L.expect i (fun a => ∑ x ∈ s, redPart red (L.nextProb a) x) ≤
    L.expect (i+1) (fun a => -log (E.mass a)) - L.expect i (fun a => -log (E.mass a)) := by
  rw [L.cost_step hi]
  apply L.expect_mono
  intro a ha hp
  have hm := E.support i hi.le a ha hp
  let u := fun x => E.mass (x::a) / E.mass a
  have hpos (x : ι) (hx : x ∈ s) (h : 0 < L.nextProb a x) : 0 < E.mass (x::a) := by
    apply E.support _ hi _ (cons_word ha hx)
    rw [← L.mass_next hi ha hx]
    exact mul_pos hp h
  have hsum : (∑ x ∈ s, if red x then u x else 0) + E.blank a / E.mass a ≤ 1 := by
    have hh := div_le_div_of_nonneg_right (E.sum i hi a ha) hm.le
    rw [div_self hm.ne',add_div] at hh
    simpa only [u,div_eq_mul_inv,sum_mul,ite_mul,zero_mul] using hh
  refine (red_predict s red (L.nextProb a) u (E.blank a / E.mass a)
    (fun x _ => L.next_nn a x) (L.next_total hi ha hp)
    (fun x _ => div_nonneg (E.nn _) hm.le) (div_nonneg (E.bn a) hm.le)
    (fun x hx h => div_pos (hpos x hx h) hm)
    (fun x hx hr => by unfold u; rw [E.erase i hi a ha x hx hr]) hsum).trans_eq ?_
  apply sum_congr rfl
  intro x hx
  rcases (L.next_nn a x).eq_or_lt with hz|hz
  · rw [← hz,zero_mul,zero_mul]
  unfold u
  rw [log_div (hpos x hx hz).ne' hm.ne']
  ring

include E in
theorem red_chain :
    (∑ i ∈ range k, L.expect i (fun a => ∑ x ∈ s, redPart red (L.nextProb a) x)) ≤
    L.expect k (fun a => -log (E.mass a)) := by
  have hh := sum_le_sum (s := range k) (fun i hi => L.red_step E (mem_range.mp hi))
  rw [sum_range_sub (fun i => L.expect i (fun a => -log (E.mass a)))] at hh
  have h₀ : L.expect 0 (fun a => -log (E.mass a)) = 0 := by
    simp [expect,words,E.root]
  rwa [h₀,sub_zero] at hh

end PrefixLaw
end
end RandomGrid.Tagged
