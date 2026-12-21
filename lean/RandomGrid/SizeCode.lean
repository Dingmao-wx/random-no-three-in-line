import RandomGrid.ScanRate
import RandomGrid.Deletion

/-! A variable-length code for legal outputs of any size. A short
output lists every site. A long output lists a k-set and its extras.
Using a common header costs only log(N+1). -/
namespace RandomGrid.Scan
open Real Finset Coupling
noncomputable section
open scoped Classical

variable {n k j : ℕ}

def extra (k j : ℕ) := if j < k then j else j-k

theorem extra_real (k j : ℕ) :
    (extra k j:ℝ) = (j:ℝ)-k + (if j < k then (k:ℝ) else 0) := by
  unfold extra
  split
  · ring
  · rw [Nat.cast_sub (by omega),add_zero]

theorem layer_code (S : Finset (Point n)) (hz : 0 < Z S k) (j : ℕ) :
    Z S j ≤ Z S k * S.card ^ extra k j := by
  rw [extra]
  split
  · have hh : Z S j ≤ S.card.choose j := by
      rw [← card_powersetCard]
      exact card_le_card (filter_subset _ _)
    exact (hh.trans (Nat.choose_le_pow _ _)).trans (Nat.le_mul_of_pos_left _ hz)
  · exact (deletion_count S S (k := k) (j := j) (by simp; omega)).trans
      (Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _))

def outputs (S : Finset (Point n)) := S.powerset.filter Legal

theorem mem_outputs {S X : Finset (Point n)} : X ∈ outputs S ↔ X ⊆ S ∧ Legal X := by
  simp [outputs]

def code (S : Finset (Point n)) (k j : ℕ) :=
  log (Z S k:ℝ)+log ((S.card:ℝ)+1)+(extra k j:ℝ)*log (S.card:ℝ)

theorem layer_exp (S : Finset (Point n)) (hp : 0 < S.card) (hz : 0 < Z S k) (j : ℕ) :
    (Z S j:ℝ)*exp (-code S k j) ≤ 1/((S.card:ℝ)+1) := by
  have hu : (Z S j:ℝ) ≤ (Z S k:ℝ) * (S.card:ℝ)^extra k j := by exact_mod_cast layer_code S hz j
  rw [code,exp_neg,exp_add,exp_add,exp_log (by positivity),exp_log (by positivity),
    ← log_pow,exp_log (by positivity),← div_eq_mul_inv]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (S.card:ℝ)+1)).trans_eq (by ring)

theorem kraft (S : Finset (Point n)) (hp : 0 < S.card) (hz : 0 < Z S k) :
    ∑ X ∈ outputs S, exp (-code S k X.card) ≤ 1 := by
  have hm : ∀ X ∈ outputs S, X.card ∈ range (S.card+1) :=
    fun _ h => mem_range.mpr (Nat.lt_succ_of_le (card_le_card (mem_outputs.mp h).1))
  rw [← sum_fiberwise_of_maps_to (g := Finset.card) hm]
  refine (sum_le_card_nsmul _ _ (1/((S.card:ℝ)+1)) ?_).trans ?_
  · intro j _
    have he : (outputs S).filter (fun X => X.card = j) = layer S j := by
      ext X
      simp only [mem_filter,mem_outputs,mem_layer]
      tauto
    rw [he]
    refine le_trans ?_ (layer_exp S hp hz j)
    have ht : (∑ X ∈ layer S j, exp (-code S k X.card)) =
        ∑ _X ∈ layer S j, exp (-code S k j) := by
      apply sum_congr rfl
      intro X hx
      rw [(mem_layer.mp hx).1.2]
    rw [ht,sum_const,nsmul_eq_mul]
    exact le_rfl
  · rw [card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_one_div,
      div_self (by positivity : (S.card:ℝ)+1 ≠ 0)]

end
end RandomGrid.Scan
