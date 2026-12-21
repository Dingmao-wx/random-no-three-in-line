import RandomGrid.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Restricted fractional moments and the two deterministic overlap reductions (§6). -/
namespace RandomGrid
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V]

/-- The restriction is on the raw intersection size. For k > 0 take
    A r := (r : ℝ) / k ∈ allowed. -/
def neighbours (F : Finset (Finset V)) (A : ℕ → Prop) (X : Finset V) :=
  by classical exact F.filter fun Y => A (X ∩ Y).card

@[simp] lemma mem_neighbours {F : Finset (Finset V)} {A : ℕ → Prop} {X Y : Finset V} :
    Y ∈ neighbours F A X ↔ Y ∈ F ∧ A (X ∩ Y).card := by
  classical
  simp [neighbours]

def U (F : Finset (Finset V)) (A : ℕ → Prop) (θ : ℝ) : ℝ :=
  ∑ X ∈ F, ((neighbours F A X).card : ℝ) ^ θ

theorem U_nonneg (F : Finset (Finset V)) (A : ℕ → Prop) (θ : ℝ) :
    0 ≤ U F A θ :=
  sum_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem U_all (F : Finset (Finset V)) {θ : ℝ} (hθ : 0 < θ) :
    U F (fun _ => True) θ = (F.card : ℝ) ^ (1 + θ) := by
  classical
  by_cases h : F = ∅
  · simp [h, U, Real.zero_rpow (show (1:ℝ) + θ ≠ 0 by linarith)]
  have hp : (0:ℝ) < F.card := by exact_mod_cast (card_pos.mpr (nonempty_iff_ne_empty.mpr h))
  simp [U, neighbours, Real.rpow_add hp, nsmul_eq_mul]

/-- Probability of A under two independent uniform draws on nonempty F. -/
def pairProb (F : Finset (Finset V)) (A : ℕ → Prop) : ℝ :=
  (∑ X ∈ F, (neighbours F A X).card / (F.card : ℝ)) / F.card

theorem pairProb_le {F : Finset (Finset V)} (hf : F.Nonempty)
    (A : ℕ → Prop) {θ : ℝ} (hθ : 0 < θ) (h1 : θ ≤ 1) :
    pairProb F A ≤ U F A θ / (F.card : ℝ) ^ (1 + θ) := by
  have hp : (0:ℝ) < F.card := by exact_mod_cast card_pos.mpr hf
  have aux (X : Finset V) :
      (neighbours F A X).card / (F.card : ℝ) ≤
        ((neighbours F A X).card : ℝ) ^ θ / (F.card : ℝ) ^ θ := by
    rw [← Real.div_rpow (Nat.cast_nonneg _) hp.le]
    have hn : (neighbours F A X).card ≤ F.card :=
      card_le_card fun _ hy => (mem_neighbours.mp hy).1
    have hr : (neighbours F A X).card / (F.card : ℝ) ≤ 1 :=
      (div_le_one hp).mpr (by exact_mod_cast hn)
    rcases (show 0 ≤ (neighbours F A X).card / (F.card : ℝ) by positivity).eq_or_lt with hz | hz
    · rw [← hz, Real.zero_rpow hθ.ne']
    · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hz hr h1
  unfold pairProb U
  rw [Real.rpow_add hp, Real.rpow_one, mul_comm (F.card : ℝ), div_mul_eq_div_div]
  apply div_le_div_of_nonneg_right _ hp.le
  simpa only [div_eq_mul_inv, sum_mul] using
    (sum_le_sum (s := F) fun X _ => aux X)

theorem card_directed_triangle (X W Y : Finset V) :
    (X \ Y).card ≤ (X \ W).card + (W \ Y).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro i hi
  obtain ⟨hx, hy⟩ := mem_sdiff.mp hi
  by_cases hw : i ∈ W
  · exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨hw, hy⟩))
  · exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨hx, hw⟩))

def far (k : ℕ) (δ : ℝ) (r : ℕ) : Prop := (r : ℝ) ≤ (1 - δ / 2) * k

theorem far_witness {X Y W : Finset V} {k : ℕ} {δ : ℝ}
    (hx : X.card = k) (hw : W.card = k) (hd : δ * k ≤ ((X \ Y).card : ℝ)) :
    far k δ (W ∩ X).card ∨ far k δ (W ∩ Y).card := by
  have ht : ((X \ Y).card : ℝ) ≤ ((X \ W).card : ℝ) + (W \ Y).card := by
    exact_mod_cast card_directed_triangle X W Y
  have h₁ : ((X \ W).card : ℝ) + (X ∩ W).card = k := by
    exact_mod_cast (card_sdiff_add_card_inter X W).trans hx
  have h₂ : ((W \ Y).card : ℝ) + (W ∩ Y).card = k := by
    exact_mod_cast (card_sdiff_add_card_inter W Y).trans hw
  rw [inter_comm W X]
  unfold far
  by_cases h : ((X ∩ W).card : ℝ) ≤ (1 - δ / 2) * k
  · exact Or.inl h
  · right; linarith

theorem diameter_le_U {n k : ℕ} {R : Finset (Point n)} {δ θ : ℝ} (hθ : 0 ≤ θ)
    {X Y : Finset (Point n)} (hx : X ∈ layer R k) (hy : Y ∈ layer R k)
    (hd : δ * k ≤ ((X \ Y).card : ℝ)) :
    1 ≤ (Z R k : ℝ) ∧ (Z R k : ℝ) ≤ U (layer R k) (far k δ) θ := by
  have hc : 1 ≤ (layer R k).card := card_pos.mpr ⟨X, hx⟩
  refine ⟨by unfold Z; exact_mod_cast hc, ?_⟩
  unfold Z U
  calc
    _ = ∑ _W ∈ layer R k, (1:ℝ) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro W hw
      have hn : (neighbours (layer R k) (far k δ) W).Nonempty := by
        rcases far_witness (mem_layer.mp hx).1.2 (mem_layer.mp hw).1.2 hd with h | h
        · exact ⟨X, mem_neighbours.mpr ⟨hx, h⟩⟩
        · exact ⟨Y, mem_neighbours.mpr ⟨hy, h⟩⟩
      exact Real.one_le_rpow (by exact_mod_cast (show 1 ≤ _ from card_pos.mpr hn)) hθ

end
end RandomGrid
