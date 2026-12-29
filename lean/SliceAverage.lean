import SliceTree
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Exact averaging identities for successive uniform restrictions. -/
namespace SliceLaw
open Finset
noncomputable section
variable {α β : Type*}

def avg (V : Finset α) (k : ℕ) (g : Finset α → ℝ) : ℝ :=
  (V.card.choose k : ℝ)⁻¹ * ∑ S ∈ V.powersetCard k, g S

theorem pos_choose {k n : ℕ} (h : k ≤ n) : 0 < (n.choose k : ℝ) :=
  by exact_mod_cast Nat.choose_pos h

theorem avg_eq {V : Finset α} {k : ℕ} {g h : Finset α → ℝ}
    (he : ∀ S ∈ V.powersetCard k, g S = h S) : avg V k g = avg V k h :=
  congrArg (fun t : ℝ => (V.card.choose k : ℝ)⁻¹ * t) (sum_congr rfl he)

theorem avg_le {V : Finset α} {k : ℕ} {g h : Finset α → ℝ}
    (he : ∀ S ∈ V.powersetCard k, g S ≤ h S) : avg V k g ≤ avg V k h :=
  mul_le_mul_of_nonneg_left (sum_le_sum he) (by positivity)

theorem abs_avg (V : Finset α) (k : ℕ) (g : Finset α → ℝ) :
    |avg V k g| ≤ avg V k (fun S => |g S|) := by
  unfold avg
  rw [abs_mul, abs_of_nonneg (show 0 ≤ (V.card.choose k : ℝ)⁻¹ by positivity)]
  exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)

theorem avg_mul (V : Finset α) (k : ℕ) (b : ℝ) (g : Finset α → ℝ) :
    avg V k (fun S => b * g S) = b * avg V k g := by
  unfold avg
  rw [← mul_sum, mul_left_comm]

theorem avg_sum (V : Finset α) (k : ℕ) (B : Finset β) (g : β → Finset α → ℝ) :
    avg V k (fun S => ∑ i ∈ B, g i S) = ∑ i ∈ B, avg V k (g i) := by
  unfold avg
  rw [sum_comm, mul_sum]

variable [DecidableEq α]

theorem interval_card {V D : Finset α} (hD : D ⊆ V) {k : ℕ} (hk : D.card ≤ k) :
    ((V.powersetCard k).filter (D ⊆ ·)).card =
      (V.card - D.card).choose (k - D.card) := by
  rw [← card_sdiff hD, ← card_powersetCard]
  refine card_bij' (fun S _ => S \ D) (fun T _ => D ∪ T) ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨m,d⟩ := mem_filter.mp hS
    obtain ⟨v,c⟩ := mem_powersetCard.mp m
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff v (Subset.refl _), by rw [card_sdiff d,c]⟩
  · intro T hT
    obtain ⟨v,c⟩ := mem_powersetCard.mp hT
    have dis : Disjoint D T := Disjoint.mono_right v disjoint_sdiff
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset hD (v.trans sdiff_subset),
      by rw [card_union_of_disjoint dis,c]; omega⟩,subset_union_left⟩
  · intro S hS
    exact union_sdiff_of_subset (mem_filter.mp hS).2
  · intro T hT
    have dis : Disjoint D T := Disjoint.mono_right (mem_powersetCard.mp hT).1 disjoint_sdiff
    ext x
    simp only [mem_sdiff, mem_union]
    exact ⟨fun h => h.1.resolve_left h.2,fun h => ⟨Or.inr h, fun hx => disjoint_left.mp dis hx h⟩⟩

theorem avg_inside (V : Finset α) {k j : ℕ} (hk : k ≤ V.card) (hj : j ≤ k)
    (g : Finset α → ℝ) :
    avg V k (fun S => avg S j g) = avg V j g := by
  have eq (S : Finset α) (hS : S ∈ V.powersetCard k) :
      avg S j g = (k.choose j : ℝ)⁻¹ *
        ∑ D ∈ V.powersetCard j, if D ⊆ S then g D else 0 := by
    obtain ⟨v,c⟩ := mem_powersetCard.mp hS
    rw [avg,c,← sum_filter]
    have e : (V.powersetCard j).filter (· ⊆ S) = S.powersetCard j := by
      ext D
      simp only [mem_filter,mem_powersetCard]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans v,h.2⟩,h.1⟩⟩
    rw [e]
  rw [avg_eq eq, avg_mul,avg_sum]
  have m (D : Finset α) (hD : D ∈ V.powersetCard j) :
      avg V k (fun S => if D ⊆ S then g D else 0) =
      (V.card.choose k : ℝ)⁻¹ * (((V.card-j).choose (k-j) : ℝ) * g D) := by
    obtain ⟨v,c⟩ := mem_powersetCard.mp hD
    rw [avg, ← sum_filter,sum_const,nsmul_eq_mul,interval_card v (c.le.trans hj),c]
  rw [sum_congr rfl m,← mul_sum,← mul_sum,avg]
  have a := (pos_choose hk).ne'
  have b := (pos_choose hj).ne'
  have c := (pos_choose (hj.trans hk)).ne'
  have e : (V.card.choose k : ℝ) * k.choose j =
      (V.card.choose j : ℝ) * (V.card-j).choose (k-j) := by
    exact_mod_cast Nat.choose_mul hk hj
  field_simp
  rw [mul_comm (k.choose j : ℝ) (V.card.choose k : ℝ), e]
  ring

theorem avg_compl (V : Finset α) {j : ℕ} (hj : j ≤ V.card) (g : Finset α → ℝ) :
    avg V j (fun D => g (V \ D)) = avg V (V.card-j) g := by
  unfold avg
  rw [Nat.choose_symm hj]
  congr 1
  refine sum_bij' (fun D _ => V \ D) (fun D _ => V \ D) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro D h
    obtain ⟨v,c⟩ := mem_powersetCard.mp h
    exact mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff v,c]⟩
  · intro D h
    obtain ⟨v,c⟩ := mem_powersetCard.mp h
    exact mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff v,c]; omega⟩
  · exact fun _ h => Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp h).1
  · exact fun _ h => Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp h).1

end
end SliceLaw
