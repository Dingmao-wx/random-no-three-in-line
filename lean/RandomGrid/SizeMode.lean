import RandomGrid.FixedMean
import Mathlib.Tactic.LinearCombination

/-! Probability of the exact sample size under independent retention.
At an integral mean the cost of conditioning is at most N+1. -/
namespace RandomGrid
open Finset Real Filter Topology Coupling
noncomputable section

def binMass (N : ℕ) (p : ℝ) (j : ℕ) :=
  (N.choose j:ℝ) * p^j * (1-p)^(N-j)

theorem binMass_sum (N : ℕ) (p : ℝ) :
    ∑ j ∈ range (N+1), binMass N p j = 1 := by
  have hh := add_pow p (1-p) N
  rw [show p + (1-p)=1 by ring, one_pow] at hh
  refine Eq.trans ?_ hh.symm
  apply sum_congr rfl
  intro j _
  unfold binMass
  ring

theorem binMass_step {N j : ℕ} (p : ℝ) (hj : j < N) :
    binMass N p (j+1) * (((j:ℝ)+1)*(1-p)) = binMass N p j * (((N:ℝ)-j)*p) := by
  have hC : (N.choose (j+1) : ℝ) * (j+1 : ℝ) = N.choose j * ((N:ℝ)-j) := by
    rw [← Nat.cast_sub hj.le]
    exact_mod_cast Nat.choose_succ_right_eq N j
  have hp : (1-p)^(N-j) = (1-p)^(N-(j+1))*(1-p) := by
    rw [← pow_succ,show N-(j+1)+1=N-j by omega]
  unfold binMass
  rw [hp,pow_succ]
  linear_combination p^j*p*(1-p)^(N-(j+1))*(1-p) * hC

theorem binMass_max {N b : ℕ} {p : ℝ} (hp : 0 < p) (hu : p < 1)
    (he : (N:ℝ)*p = b) (hb : b ≤ N) (j : ℕ) (hj : j ≤ N) :
    binMass N p j ≤ binMass N p b := by
  have hn (i : ℕ) : 0 ≤ binMass N p i := by
    have hh := sub_pos.mpr hu
    unfold binMass
    positivity
  have hpos (i : ℕ) : 0 < ((i:ℝ)+1)*(1-p) :=
    mul_pos (by positivity) (sub_pos.mpr hu)
  rcases le_total j b with hjb | hjb
  · suffices hh : ∀ a, j ≤ a → a ≤ b → binMass N p j ≤ binMass N p a from hh b hjb le_rfl
    intro a hja
    induction a, hja using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ i hi ih =>
      intro hi'
      have h₁ : (i:ℝ)+1 ≤ b := by exact_mod_cast (show i+1 ≤ b by omega)
      apply le_trans (ih (by omega))
      apply le_of_mul_le_mul_right _ (hpos i)
      rw [binMass_step p (by omega)]
      exact mul_le_mul_of_nonneg_left (by linarith) (hn _)
  · induction j, hjb using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih =>
      have h₁ : (b:ℝ) ≤ i := by exact_mod_cast hi
      refine le_trans ?_ (ih (by omega))
      apply le_of_mul_le_mul_right _ (hpos i)
      rw [binMass_step p (by omega)]
      exact mul_le_mul_of_nonneg_left (by linarith) (hn _)

theorem binMass_mode {N b : ℕ} {p : ℝ} (hp : 0 < p) (hu : p < 1)
    (he : (N:ℝ)*p = b) (hb : b ≤ N) :
    1 ≤ ((N:ℝ)+1) * binMass N p b := by
  calc
    _ = ∑ j ∈ range (N+1), binMass N p j := (binMass_sum N p).symm
    _ ≤ ∑ _j ∈ range (N+1), binMass N p b :=
      sum_le_sum fun j hj => binMass_max hp hu he hb j (Nat.le_of_lt_succ (mem_range.mp hj))
    _ = _ := by simp [nsmul_eq_mul]

theorem fixed_domination {V : Type*} [DecidableEq V] {S : Finset V} {b : ℕ}
    {p : ℝ} (hp : 0 < p) (hu : p < 1) (he : (S.card:ℝ)*p = b) (hb : b ≤ S.card)
    (F : Finset V → ℝ) (hf : ∀ W, 0 ≤ F W) :
    (∑ W ∈ S.powersetCard b, fixed S b W * F W) ≤
      ((S.card:ℝ)+1) * ∑ W ∈ S.powerset, bern S p W * F W := by
  rw [mul_sum]
  have hs : S.powersetCard b ⊆ S.powerset := fun _ hw =>
    mem_powerset.mpr (mem_powersetCard.mp hw).1
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun W _ _ =>
    mul_nonneg (by positivity) (mul_nonneg (bern_nonneg hp.le hu.le _ W) (hf W))))
  apply sum_le_sum
  intro W hw
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hf W)
  obtain ⟨hW,hc⟩ := mem_powersetCard.mp hw
  have hch : (0:ℝ) < S.card.choose b := by exact_mod_cast Nat.choose_pos hb
  rw [fixed,bern,card_sdiff hW,hc, inv_le_iff_one_le_mul₀ hch]
  have hh := binMass_mode hp hu he hb
  unfold binMass at hh
  linarith

end
end RandomGrid
