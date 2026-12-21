import RandomGrid.Erasure

/-! Weighted entropy balance used in (9). The reference masses can
vanish on colours that never occur. -/
namespace RandomGrid.Tagged
open Finset Real
noncomputable section

variable {ι : Type*} (red : ι → Prop) [DecidablePred red]
def coeff (q : ℝ) (x : ι) := if red x then 1 else q

theorem tag_balance (x : ι) (q : ℝ) (p u : ι → ℝ) (hu : u x = 0 → p x = 0) :
    coeff red q x * term (p x) (u x) + q * entropyTerm (p x) -
      (q-1) * redPart red p x = p x * (-coeff red q x * log (u x)) := by
  by_cases hp : p x = 0
  · simp [hp,term,entropyTerm,redPart]
  have hn : u x ≠ 0 := fun hz => hp (hu hz)
  unfold coeff term entropyTerm redPart
  rw [log_div hp hn]
  by_cases hr : red x <;> simp only [hr,if_true,if_false,entropyTerm] <;> ring

theorem balance (s : Finset ι) (q : ℝ) (p u : ι → ℝ)
    (hu : ∀ x ∈ s, u x = 0 → p x = 0) :
    info s p (coeff red q) u + q * (∑ x ∈ s, entropyTerm (p x)) -
      (q-1) * (∑ x ∈ s, redPart red p x) =
      ∑ x ∈ s, p x * (-coeff red q x * log (u x)) := by
  rw [info,mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl (fun x hx => tag_balance red x q p u (hu x hx))

namespace PrefixLaw
variable [DecidableEq ι] {s : Finset ι} {k : ℕ} (L : PrefixLaw s k)

def stepInfo (q : ℝ) (u : ι → ℝ) (i : ℕ) :=
  L.expect i (fun a => info s (L.nextProb a) (coeff red q) u)

def cross (q : ℝ) (u : ι → ℝ) :=
  ∑ x ∈ s, L.mass [x] * (-coeff red q x * log (u x))

def redCost := L.expect k (fun a => -log (L.traceMass red k (a.map (symbol red))))

theorem expected_linear {i : ℕ} (hi : i < k) (v : ι → ℝ) :
    L.expect i (fun a => ∑ x ∈ s, L.nextProb a x * v x) =
      ∑ x ∈ s, L.mass [x] * v x := by
  unfold expect
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  rw [← L.marginal hi hx,expect,sum_mul]
  exact sum_congr rfl (fun _ _ => (mul_assoc _ _ _).symm)

theorem balance_step (q : ℝ) (u : ι → ℝ) {i : ℕ} (hi : i < k)
    (hu : ∀ a ∈ words s i, ∀ x ∈ s, u x = 0 → L.nextProb a x = 0) :
    L.stepInfo red q u i + q * L.expect i (fun a => ∑ x ∈ s, entropyTerm (L.nextProb a x)) -
      (q-1) * L.expect i (fun a => ∑ x ∈ s, redPart red (L.nextProb a) x) =
      L.cross red q u := by
  rw [cross,← L.expected_linear hi (fun x => -coeff red q x * log (u x))]
  unfold stepInfo expect
  rw [mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro a ha
  dsimp only
  rw [← balance red s q (L.nextProb a) u (hu a ha)]
  ring

theorem entropy_bound {q : ℝ} (hq : 1 < q) (u : ι → ℝ)
    (hu : ∀ i < k, ∀ a ∈ words s i, ∀ x ∈ s, u x = 0 → L.nextProb a x = 0) :
    q * L.entropy k - (q-1) * L.redCost red ≤
      k * L.cross red q u - ∑ i ∈ range k, L.stepInfo red q u i := by
  have hh := sum_congr (s₁ := range k) rfl
    (fun i hi => L.balance_step red q u (mem_range.mp hi) (hu i (mem_range.mp hi)))
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,L.chain,sum_const,
    card_range,nsmul_eq_mul] at hh
  unfold redCost
  linarith only [hh, mul_le_mul_of_nonneg_left (L.red_trace_bound red) (sub_nonneg.mpr hq.le)]

end PrefixLaw
end
end RandomGrid.Tagged
