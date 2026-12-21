import RandomGrid.Formula8
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The tilted law on (C,X) before ordering the tagged sites, and the
exact entropy identity in (9). Empty fibres have probability zero. -/
namespace RandomGrid
open Real Finset
noncomputable section
namespace Tagged
variable {V : Type*} [DecidableEq V]

def entropyTerm (u : ℝ) := -(u * log u)

def mass (w q S : ℝ) := w^q / S
def atom (w q S : ℝ) := w^(q-1) / S

theorem mass_eq {w : ℝ} (hw : 0 ≤ w) {q : ℝ} (hq : 1 < q) (S : ℝ) :
    w * atom w q S = mass w q S := by
  unfold atom mass
  have he := Real.rpow_add_of_nonneg hw (show (0:ℝ) ≤ 1 by norm_num) (sub_nonneg.mpr hq.le)
  rw [show 1+(q-1)=q by ring,Real.rpow_one] at he
  rw [← mul_div_assoc, ← he]

theorem entropy_fibre {w : ℝ} (hw : 0 ≤ w) {q S : ℝ} (hq : 1 < q) (hs : 0 < S) :
    q * (w * entropyTerm (atom w q S)) - (q-1) * entropyTerm (mass w q S) =
      mass w q S * log S := by
  rcases hw.eq_or_lt with h|h
  · simp [← h,mass,entropyTerm,Real.zero_rpow (zero_lt_one.trans hq).ne']
  unfold entropyTerm
  rw [mul_neg,← mul_assoc w, mass_eq h.le hq]
  have h₁ : log (atom w q S) = (q-1)*log w - log S := by
    rw [atom,log_div (rpow_pos_of_pos h _).ne' hs.ne',log_rpow h]
  have h₂ : log (mass w q S) = q*log w - log S := by
    rw [mass,log_div (rpow_pos_of_pos h _).ne' hs.ne',log_rpow h]
  rw [h₁,h₂]
  ring

variable {D : Finset V} {F : Finset (Finset V)} {r : ℕ} {q : ℝ}

def coreLaw (D : Finset V) (F : Finset (Finset V)) (r : ℕ) (q : ℝ) (C : Finset V) :=
  mass ((covers F C).card:ℝ) q (overlapSum D F r q)

def pairAtom (D : Finset V) (F : Finset (Finset V)) (r : ℕ) (q : ℝ) (C : Finset V) :=
  atom ((covers F C).card:ℝ) q (overlapSum D F r q)

def pairEntropy (D : Finset V) (F : Finset (Finset V)) (r : ℕ) (q : ℝ) :=
  ∑ C ∈ D.powersetCard r, ∑ _X ∈ covers F C, entropyTerm (pairAtom D F r q C)

def coreEntropy (D : Finset V) (F : Finset (Finset V)) (r : ℕ) (q : ℝ) :=
  ∑ C ∈ D.powersetCard r, entropyTerm (coreLaw D F r q C)

theorem marginal (D : Finset V) (F : Finset (Finset V)) (r : ℕ) (hq : 1 < q) (C : Finset V) :
    (∑ _X ∈ covers F C, pairAtom D F r q C) = coreLaw D F r q C := by
  rw [sum_const,nsmul_eq_mul]
  exact mass_eq (Nat.cast_nonneg _) hq _

theorem normalized (hs : 0 < overlapSum D F r q) :
    ∑ C ∈ D.powersetCard r, coreLaw D F r q C = 1 := by
  unfold coreLaw mass
  simp only [div_eq_mul_inv,← sum_mul]
  exact mul_inv_cancel₀ hs.ne'

theorem pair_probability (hq : 1 < q) (hs : 0 < overlapSum D F r q) :
    (∀ C, 0 ≤ pairAtom D F r q C) ∧
    (∑ C ∈ D.powersetCard r, ∑ _X ∈ covers F C, pairAtom D F r q C) = 1 := by
  constructor
  · intro C
    exact div_nonneg (rpow_nonneg (Nat.cast_nonneg _) _) hs.le
  · simp_rw [marginal D F r hq]
    exact normalized hs

theorem entropy_identity (hq : 1 < q) (hs : 0 < overlapSum D F r q) :
    log (overlapSum D F r q) = q * pairEntropy D F r q - (q-1) * coreEntropy D F r q := by
  calc
    _ = (∑ C ∈ D.powersetCard r, coreLaw D F r q C) * log (overlapSum D F r q) := by
      rw [normalized hs,one_mul]
    _ = _ := by
      unfold pairEntropy coreEntropy
      rw [sum_mul,mul_sum,mul_sum,← sum_sub_distrib]
      apply sum_congr rfl
      intro C _
      rw [sum_const,nsmul_eq_mul]
      exact (entropy_fibre (Nat.cast_nonneg _) hq hs).symm

end Tagged
end
end RandomGrid
