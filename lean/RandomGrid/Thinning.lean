import RandomGrid.Models

/-! Thinning and the survival of a single legal witness, §5. -/
namespace RandomGrid
open Finset
noncomputable section

variable {V : Type*} [DecidableEq V]

theorem thin_mass {S T : Finset V} (ht : T ⊆ S) (p u : ℝ) :
    (∑ R ∈ covers S.powerset T, bern S p R * bern R u T) = bern S (p*u) T := by
  have h : (∑ E ∈ (S \ T).powerset, (p*u)^T.card *
      ((p*(1-u))^E.card * (1-p)^((S \ T) \ E).card)) = bern S (p*u) T := by
    have h₁ := prod_add (fun _ : V => p*(1-u)) (fun _ => 1-p) (S \ T)
    simp only [prod_const, show p*(1-u)+(1-p) = 1-p*u by ring] at h₁
    rw [← mul_sum, ← h₁]
    rfl
  refine Eq.trans ?_ h
  apply sum_bij' (fun R _ => R \ T) (fun E _ => E ∪ T)
  · intro R hR
    exact mem_powerset.mpr (sdiff_subset_sdiff
      (mem_powerset.mp (mem_filter.mp hR).1) (Subset.refl _))
  · intro E hE
    have hs : E ⊆ S \ T := mem_powerset.mp hE
    exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset (hs.trans sdiff_subset) ht),
      subset_union_right⟩
  · intro R hR
    exact sdiff_union_of_subset (mem_filter.mp hR).2
  · intro E hE
    have hs : E ⊆ S \ T := mem_powerset.mp hE
    ext x
    simp only [mem_sdiff, mem_union]
    exact ⟨fun hx => hx.1.resolve_right hx.2, fun hx => ⟨Or.inl hx, (mem_sdiff.mp (hs hx)).2⟩⟩
  · intro R hR
    have htr := (mem_filter.mp hR).2
    have hc : R.card = T.card + (R \ T).card := by
      rw [card_sdiff htr, Nat.add_sub_of_le (card_le_card htr)]
    have he : (S \ T) \ (R \ T) = S \ R := by
      ext x
      simp only [mem_sdiff]
      exact ⟨fun h => ⟨h.1.1, fun hr => h.2 ⟨hr, h.1.2⟩⟩,
        fun h => ⟨⟨h.1, fun hx => h.2 (htr hx)⟩, fun hx => h.2 hx.1⟩⟩
    unfold bern
    rw [hc, pow_add, he, mul_pow, mul_pow]
    ring

theorem thin_compose (S : Finset V) (p u : ℝ) (f : Finset V → ℝ) :
    (∑ R ∈ S.powerset, bern S p R * ∑ T ∈ R.powerset, bern R u T * f T) =
    ∑ T ∈ S.powerset, bern S (p*u) T * f T := by
  have he (R : Finset V) (hr : R ∈ S.powerset) :
      R.powerset = S.powerset.filter (fun T => T ⊆ R) := by
    ext T
    simp only [mem_filter, mem_powerset]
    exact ⟨fun h => ⟨h.trans (mem_powerset.mp hr), h⟩, And.right⟩
  calc
    _ = ∑ R ∈ S.powerset, ∑ T ∈ S.powerset.filter (fun T => T ⊆ R),
        (bern S p R * bern R u T) * f T := by
      apply sum_congr rfl
      intro R hR
      rw [he R hR, mul_sum]
      exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
    _ = _ := by
      rw [swap_filtered S.powerset S.powerset (fun R T => T ⊆ R)]
      apply sum_congr rfl
      intro T hT
      rw [← sum_mul, ← thin_mass (mem_powerset.mp hT)]
      rfl

def hitProb {n : ℕ} (S : Finset (Point n)) (p : ℝ) (k : ℕ) :=
  ∑ R ∈ S.powerset, bern S p R * (if k ≤ M R then (1:ℝ) else 0)

theorem witness_survives {n k : ℕ} {R : Finset (Point n)} {u : ℝ}
    (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    (if k ≤ M R then (1:ℝ) else 0) * u^k ≤ hitProb R u k := by
  have nn (T : Finset (Point n)) (_ : T ∈ R.powerset) :
      0 ≤ bern R u T * (if k ≤ M T then (1:ℝ) else 0) :=
    mul_nonneg (bern_nonneg hu hu1 _ _) (by split <;> norm_num)
  unfold hitProb
  split
  next hk =>
    obtain ⟨X,hx⟩ := card_pos.mp ((hit_iff R k).mpr hk)
    obtain ⟨⟨hs, he⟩, hl⟩ := mem_layer.mp hx
    rw [one_mul, show u^k = ∑ T ∈ covers R.powerset X, bern R u T by
      rw [bern_contains u hs, he]]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (show covers R.powerset X ⊆ R.powerset from filter_subset _ _)
      (fun i hi _ => nn i hi))
    apply sum_le_sum
    intro T ht
    rw [if_pos (he.symm.trans_le (le_maximum (mem_filter.mp ht).2 hl)), mul_one]
  next => rw [zero_mul]; exact sum_nonneg nn

theorem thinning_lower {n : ℕ} (S : Finset (Point n)) (k : ℕ)
    {p u : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    hitProb S p k * u ^ k ≤ hitProb S (p*u) k := by
  unfold hitProb
  rw [sum_mul, ← thin_compose S p u (fun T => if k ≤ M T then (1:ℝ) else 0)]
  apply sum_le_sum
  intro R hr
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (witness_survives hu hu1) (bern_nonneg hp hp1 _ _)

end
end RandomGrid
