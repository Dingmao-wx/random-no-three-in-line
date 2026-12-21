import RandomGrid.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The finite deletion bound behind the amplification in §5. -/
namespace RandomGrid
open Finset

theorem deletion_count {n j k : ℕ} (R T : Finset (Point n))
    (h : k + (R \ T).card ≤ j) :
    Z R j ≤ Z T k * R.card.choose (j - k) := by
  let extra := R.powersetCard (j - k)
  let pairs := layer T k ×ˢ extra
  let join : Finset (Point n) × Finset (Point n) → Finset (Point n) := fun p => p.2 ∪ p.1
  have cover : layer R j ⊆ pairs.image join := by
    intro X hx
    obtain ⟨⟨hs, hj⟩, hl⟩ := mem_layer.mp hx
    have hb : (X \ T).card ≤ (R \ T).card := card_le_card (sdiff_subset_sdiff hs (Subset.refl _))
    have hcard := card_sdiff_add_card_inter X T
    obtain ⟨Y, hy, hyk⟩ := exists_subset_card_eq (s := X ∩ T) (show k ≤ (X ∩ T).card by omega)
    have hyx : Y ⊆ X := hy.trans inter_subset_left
    have hyt : Y ⊆ T := hy.trans inter_subset_right
    have hd : (X \ Y).card = j - k := by
      have e := card_sdiff_add_card_inter X Y
      rw [inter_eq_right.mpr hyx] at e
      omega
    have he : X \ Y ∈ extra := mem_powersetCard.mpr ⟨sdiff_subset.trans hs, hd⟩
    have hm : Y ∈ layer T k := mem_layer.mpr ⟨⟨hyt, hyk⟩, hl.subset hyx⟩
    exact mem_image.mpr ⟨(Y, X \ Y), mem_product.mpr ⟨hm, he⟩, sdiff_union_of_subset hyx⟩
  calc
    Z R j ≤ (pairs.image join).card := card_le_card cover
    _ ≤ pairs.card := card_image_le
    _ = _ := by simp [pairs, extra, Z]

end RandomGrid
