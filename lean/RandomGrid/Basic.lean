import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fin.Basic

/-! Integer grid model and the exact fixed-size events in §1. -/
namespace RandomGrid

abbrev Point (n : ℕ) := Fin n × Fin n

def det {n : ℕ} (x y z : Point n) : ℤ :=
  ((y.1.val : ℤ) - x.1.val) * ((z.2.val : ℤ) - x.2.val) -
  ((y.2.val : ℤ) - x.2.val) * ((z.1.val : ℤ) - x.1.val)

def Legal {n : ℕ} (S : Finset (Point n)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → y ≠ z → x ≠ z → det x y z ≠ 0

theorem Legal.subset {n : ℕ} {S T : Finset (Point n)} (h : Legal S)
    (hT : T ⊆ S) : Legal T :=
  fun x hx y hy z hz => h x (hT hx) y (hT hy) z (hT hz)

open Finset

noncomputable def layer {n : ℕ} (R : Finset (Point n)) (k : ℕ) :=
  by classical exact (R.powersetCard k).filter Legal

@[simp] theorem mem_layer {n k : ℕ} {X R : Finset (Point n)} :
    X ∈ layer R k ↔ (X ⊆ R ∧ X.card = k) ∧ Legal X := by
  classical
  simp only [layer, mem_filter, mem_powersetCard]

noncomputable def Z {n : ℕ} (R : Finset (Point n)) (k : ℕ) := (layer R k).card

noncomputable def M {n : ℕ} (R : Finset (Point n)) : ℕ :=
  by classical exact (R.powerset.filter Legal).sup Finset.card

theorem layer_mono {n k : ℕ} {R T : Finset (Point n)} (h : R ⊆ T) :
    layer R k ⊆ layer T k := by
  intro X hX
  obtain ⟨⟨hx, hxk⟩, hl⟩ := mem_layer.mp hX
  exact mem_layer.mpr ⟨⟨hx.trans h, hxk⟩, hl⟩

theorem legal_empty (n : ℕ) : Legal (∅ : Finset (Point n)) := by
  simp [Legal]

theorem maximum_attained {n : ℕ} (R : Finset (Point n)) :
    ∃ X ⊆ R, Legal X ∧ X.card = M R := by
  classical
  have h : (R.powerset.filter Legal).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), legal_empty _⟩⟩
  obtain ⟨X, hx, he⟩ := Finset.exists_mem_eq_sup _ h Finset.card
  obtain ⟨hs, hl⟩ := mem_filter.mp hx
  exact ⟨X, mem_powerset.mp hs, hl, he.symm⟩

theorem le_maximum {n : ℕ} {R X : Finset (Point n)} (h : X ⊆ R) (hl : Legal X) :
    X.card ≤ M R := by
  classical
  exact le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr h, hl⟩)

theorem hit_iff {n : ℕ} (R : Finset (Point n)) (k : ℕ) :
    0 < Z R k ↔ k ≤ M R := by
  rw [Z, card_pos]
  constructor
  · rintro ⟨X, hX⟩
    obtain ⟨⟨hs, he⟩, hl⟩ := mem_layer.mp hX
    exact he ▸ le_maximum hs hl
  · intro hk
    obtain ⟨X, hx, hl, he⟩ := maximum_attained R
    obtain ⟨Y, hy, hY⟩ := exists_subset_card_eq (s := X) (he.symm ▸ hk)
    exact ⟨Y, mem_layer.mpr ⟨⟨hy.trans hx, hY⟩, hl.subset hy⟩⟩

theorem maximum_loss {n : ℕ} (R T : Finset (Point n)) :
    M R ≤ M T + (R \ T).card := by
  obtain ⟨X, hx, hl, he⟩ := maximum_attained R
  have h₁ := le_maximum (inter_subset_right (s₁ := X) (s₂ := T))
    (hl.subset inter_subset_left)
  have h₂ : (X \ T).card ≤ (R \ T).card := card_le_card (sdiff_subset_sdiff hx (Subset.refl _))
  have h₃ := card_sdiff_add_card_inter X T
  omega

end RandomGrid
