import RandomGrid.Expansion

/-! Finite independent masks and uniform masks of a prescribed size. -/
namespace RandomGrid
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V]

def bern (S : Finset V) (p : ℝ) (R : Finset V) : ℝ :=
  p ^ R.card * (1 - p) ^ (S \ R).card

theorem bern_sum (S : Finset V) (p : ℝ) : ∑ R ∈ S.powerset, bern S p R = 1 := by
  simpa [bern] using (prod_add (fun _ : V => p) (fun _ => 1-p) S).symm

theorem bern_nonneg {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (S R : Finset V) :
    0 ≤ bern S p R := mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hu) _)

private lemma drop_extra {E S T : Finset V} (h : E ⊆ S \ T) : (E ∪ T) \ T = E := by
  ext x
  simp only [mem_sdiff, mem_union]
  exact ⟨fun hx => hx.1.resolve_right hx.2, fun hx => ⟨Or.inl hx, (mem_sdiff.mp (h hx)).2⟩⟩

theorem bern_contains {S T : Finset V} (p : ℝ) (ht : T ⊆ S) :
    ∑ R ∈ covers S.powerset T, bern S p R = p ^ T.card := by
  have h : (∑ E ∈ (S \ T).powerset, p ^ T.card * bern (S \ T) p E) = p ^ T.card := by
    rw [← mul_sum, bern_sum, mul_one]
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
    exact drop_extra (mem_powerset.mp hE)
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
    rw [hc, pow_add, he, mul_assoc]

theorem bern_bound (S : Finset V) {p : ℝ} (hp : 0 ≤ p) :
    Containment S.powerset (bern S p) p := by
  intro T
  by_cases ht : T ⊆ S
  · exact (bern_contains p ht).le
  have he : covers S.powerset T = ∅ := by
    rw [← not_nonempty_iff_eq_empty]
    rintro ⟨R, hr⟩
    exact ht ((mem_filter.mp hr).2.trans (mem_powerset.mp (mem_filter.mp hr).1))
  rw [he, sum_empty]
  exact pow_nonneg hp _

def fixed (S : Finset V) (b : ℕ) (_R : Finset V) : ℝ :=
  (S.card.choose b : ℝ)⁻¹

omit [DecidableEq V] in
theorem fixed_sum {S : Finset V} {b : ℕ} (hb : b ≤ S.card) :
    ∑ R ∈ S.powersetCard b, fixed S b R = 1 := by
  have hn : (0 : ℝ) < S.card.choose b := by exact_mod_cast Nat.choose_pos hb
  simp only [fixed, sum_const, nsmul_eq_mul, card_powersetCard, mul_inv_cancel₀ hn.ne']

theorem fixed_card {S T : Finset V} {b : ℕ} (ht : T ⊆ S) (hb : T.card ≤ b) :
    (covers (S.powersetCard b) T).card = (S.card - T.card).choose (b - T.card) := by
  rw [← card_sdiff ht, ← card_powersetCard]
  apply card_bij (fun R _ => R \ T)
  · intro R hR
    obtain ⟨hm, htr⟩ := mem_filter.mp hR
    obtain ⟨hs, he⟩ := mem_powersetCard.mp hm
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff hs (Subset.refl _), by rw [card_sdiff htr, he]⟩
  · intro R hR U hU he
    calc
      R = R \ T ∪ T := (sdiff_union_of_subset (mem_filter.mp hR).2).symm
      _ = U \ T ∪ T := by rw [he]
      _ = U := sdiff_union_of_subset (mem_filter.mp hU).2
  · intro E hE
    obtain ⟨hs, he⟩ := mem_powersetCard.mp hE
    refine ⟨E ∪ T, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset
      (hs.trans sdiff_subset) ht, ?_⟩, subset_union_right⟩, drop_extra hs⟩
    rw [card_union_of_disjoint (disjoint_of_subset_left hs sdiff_disjoint),
        he, Nat.sub_add_cancel hb]

theorem choose_ratio {N b : ℕ} (hb : b ≤ N) (hn : 0 < N) (r : ℕ) (hr : r ≤ b) :
    (b.choose r : ℝ) ≤ (N.choose r : ℝ) * ((b : ℝ) / N) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hrb : r ≤ b := by omega
    have hrN : r ≤ N := by omega
    have hn' : (0 : ℝ) < N := by exact_mod_cast hn
    have hbn : (b : ℝ) ≤ N := by exact_mod_cast hb
    have h₁ : (b.choose (r+1) : ℝ) * (r+1 : ℝ) = b.choose r * ((b-r : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq b r
    have h₂ : (N.choose (r+1) : ℝ) * (r+1 : ℝ) = N.choose r * ((N-r : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq N r
    have hstep : ((b-r : ℕ) : ℝ) ≤ ((N-r : ℕ) : ℝ) * ((b : ℝ)/N) := by
      rw [Nat.cast_sub hrb, Nat.cast_sub hrN, ← mul_div_assoc, le_div_iff₀ hn']
      nlinarith [mul_le_mul_of_nonneg_left hbn (Nat.cast_nonneg r : (0:ℝ) ≤ r)]
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < r+1 by positivity)
    rw [h₁, pow_succ, mul_right_comm _ _ ((r:ℝ)+1), h₂]
    exact (mul_le_mul (ih hrb) hstep (by positivity) (by positivity)).trans_eq (by ring)

theorem fixed_contains {S T : Finset V} {b : ℕ} (hb : b ≤ S.card)
    (ht : T ⊆ S) (hr : T.card ≤ b) :
    ∑ R ∈ covers (S.powersetCard b) T, fixed S b R =
      (b.choose T.card : ℝ) / S.card.choose T.card := by
  have h₁ : (0:ℝ) < S.card.choose T.card := by exact_mod_cast Nat.choose_pos (hr.trans hb)
  have h₂ : (0:ℝ) < S.card.choose b := by exact_mod_cast Nat.choose_pos hb
  simp only [fixed, sum_const, nsmul_eq_mul, fixed_card ht hr, ← div_eq_mul_inv]
  apply (div_eq_div_iff h₂.ne' h₁.ne').mpr
  rw [mul_comm, mul_comm (b.choose T.card : ℝ)]
  exact_mod_cast (Nat.choose_mul hb hr).symm

theorem fixed_bound {S : Finset V} {b : ℕ} (hb : b ≤ S.card) (hn : 0 < S.card) :
    Containment (S.powersetCard b) (fixed S b) ((b:ℝ) / S.card) := by
  intro T
  by_cases h : T ⊆ S ∧ T.card ≤ b
  · rw [fixed_contains hb h.1 h.2]
    have ht : (0:ℝ) < S.card.choose T.card := by exact_mod_cast Nat.choose_pos (h.2.trans hb)
    rw [div_le_iff₀ ht, mul_comm]
    exact choose_ratio hb hn _ h.2
  have he : covers (S.powersetCard b) T = ∅ := by
    rw [← not_nonempty_iff_eq_empty]
    rintro ⟨R, hr⟩
    obtain ⟨hm, hs⟩ := mem_filter.mp hr
    obtain ⟨hR, hc⟩ := mem_powersetCard.mp hm
    exact h ⟨hs.trans hR, hc ▸ card_le_card hs⟩
  rw [he, sum_empty]
  positivity

end
end RandomGrid
