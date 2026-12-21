import RandomGrid.Balance
import RandomGrid.EntropyReduction

/-! Colour priors and the finite entropy bound with an explicit error.
The final conversion takes the two entropy formulae for the uniformly
ordered tagged sample as separate hypotheses. -/
namespace RandomGrid.Tagged
open Real Finset
noncomputable section
variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {k r : ℕ}
    (red : ι → Prop) [DecidablePred red]

def prior (t N : ℝ) (x : ι) := if red x then t/N else (1-t)/N

theorem entropyTerm_le {t : ℝ} (ht : 0 ≤ t) : entropyTerm t ≤ 1 := by
  have hh := D_nonneg ht (by norm_num : (0:ℝ) ≤ 1) (by norm_num)
  rw [D,div_one] at hh
  unfold entropyTerm
  linarith

theorem colour_term {t N : ℝ} (ht : 0 ≤ t) (hn : 0 < N) :
    t * (-log (t/N)) ≤ t*log N + 1 := by
  rcases ht.eq_or_lt with h|h
  · simp [← h]
  rw [log_div h.ne' hn.ne']
  have hh := entropyTerm_le ht
  unfold entropyTerm at hh
  linarith

namespace PrefixLaw
variable (L : PrefixLaw s k)

theorem cross_bound {q t N : ℝ} (hq : 1 < q) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hn : 0 < N) (hk : 0 < k) (hr : ∑ x ∈ s, (if red x then L.mass [x] else 0) = t) :
    L.cross red q (prior red t N) ≤ (q-(q-1)*t)*log N + (1+q) := by
  have hh := L.children 0 hk [] (by simp [words])
  rw [L.root] at hh
  have he : L.cross red q (prior red t N) =
      t * (-log (t/N)) + (1-t)*(-q * log ((1-t)/N)) := by
    have haux : L.cross red q (prior red t N) =
        (∑ x ∈ s, if red x then L.mass [x] else 0) * (-log (t/N)) +
        ((∑ x ∈ s, L.mass [x]) - ∑ x ∈ s, if red x then L.mass [x] else 0) *
          (-q * log ((1-t)/N)) := by
      rw [cross,sub_mul,sum_mul,sum_mul,sum_mul,← sum_sub_distrib,← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      by_cases hx : red x <;> simp [coeff,prior,hx]
    rwa [hr,hh] at haux
  rw [he]
  linarith only [colour_term ht.1 hn, mul_le_mul_of_nonneg_left
    (colour_term (sub_nonneg.mpr ht.2) hn) (zero_lt_one.trans hq).le]

theorem tagged_bound {q N : ℝ} (hq : 1 < q) (hn : 0 < N)
    (hk : 0 < k) (hrk : r ≤ k)
    (hr : ∑ x ∈ s, (if red x then L.mass [x] else 0) = (r:ℝ)/k)
    (hu : ∀ i < k, ∀ a ∈ words s i, ∀ x ∈ s,
      prior red ((r:ℝ)/k) N x = 0 → L.nextProb a x = 0)
    {Hpair Hcore : ℝ}
    (hp : L.entropy k = Hpair + log (k.factorial:ℝ))
    (hc : L.redCost red ≤ Hcore + r*log (k:ℝ)) :
    q*Hpair - (q-1)*Hcore ≤
      q*((k:ℝ)*log N - log (k.factorial:ℝ)) - (q-1)*r*(log N - log (k:ℝ)) +
      (1+q)*k - ∑ i ∈ range k, L.stepInfo red q (prior red ((r:ℝ)/k) N) i := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have ht : (r:ℝ)/k ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one hk').mpr (by exact_mod_cast hrk)⟩
  have ha := L.entropy_bound red hq _ hu
  rw [hp] at ha
  have hb := mul_le_mul_of_nonneg_left (L.cross_bound red hq ht hn hk hr) hk'.le
  have he : (k:ℝ) * ((r:ℝ)/k) = r := mul_div_cancel₀ _ hk'.ne'
  linarith only [ha,hb,mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hq.le),
    congrArg (fun z => (q-1)*z*log N) he]

end PrefixLaw
end
end RandomGrid.Tagged
