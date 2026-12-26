import OneIsolate

namespace Conditioning
open Finset
variable {α : Type*} [DecidableEq α] (H : Finset (Finset α))

noncomputable def extensions (v d : Finset α) (i : ℕ) :=
  (choices H v d).filter fun y => y.card = i

/-- Fixed-size disintegration, with any additive statistic of the core. -/
theorem level_disintegrate (v : Finset α) (s i : ℕ) {M : Type*} [AddCommMonoid M]
    (f : Finset α → M) :
    (∑ a ∈ (v.powersetCard (s+i)).filter (fun a => (iso H a).card = i), f (core H a)) =
      ∑ d ∈ voidSets H v s, (extensions H v d i).card • f d := by
  classical
  symm
  rw [show (∑ d ∈ voidSets H v s, (extensions H v d i).card • f d) =
      ∑ d ∈ voidSets H v s, ∑ _y ∈ extensions H v d i, f d by simp, sum_sigma']
  refine sum_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · rintro ⟨d,y⟩ h
    obtain ⟨hd,hy⟩ := mem_sigma.mp h
    obtain ⟨hv,hc⟩ := mem_filter.mp hd
    obtain ⟨hdv,hs⟩ := mem_powersetCard.mp hv
    obtain ⟨hy,hi⟩ := mem_filter.mp hy
    obtain ⟨hyv,hok⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨union_subset hdv (mem_powerset.mp hyv), ?_⟩, ?_⟩
    · exact (card_union_of_disjoint hok.1).trans (congrArg₂ Nat.add hs hi)
    · exact (congrArg card (join H hc hok).2).trans hi
  · rintro ⟨d,y⟩ h ⟨b,x⟩ g eq
    obtain ⟨hd,hy⟩ := mem_sigma.mp h
    obtain ⟨hb,hx⟩ := mem_sigma.mp g
    have a := join H (mem_filter.mp hd).2 (mem_filter.mp (mem_filter.mp hy).1).2
    have c := join H (mem_filter.mp hb).2 (mem_filter.mp (mem_filter.mp hx).1).2
    have db := a.1.symm.trans ((congrArg (core H) eq).trans c.1)
    have yx := a.2.symm.trans ((congrArg (iso H) eq).trans c.2)
    cases db
    cases yx
    rfl
  · intro a ha
    obtain ⟨hv,hi⟩ := mem_filter.mp ha
    obtain ⟨hav,hs⟩ := mem_powersetCard.mp hv
    have hc := card_union_of_disjoint (split H a).1
    rw [rebuild, hs, hi] at hc
    refine ⟨⟨core H a, iso H a⟩, mem_sigma.mpr ⟨mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨(core_sub H a).trans hav, Nat.add_right_cancel hc.symm⟩,core_fixed H a⟩,
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset.trans hav),
        split H a⟩,hi⟩⟩,rebuild H a⟩
  · intro p h
    obtain ⟨hd,hy⟩ := mem_sigma.mp h
    exact congrArg f (join H (mem_filter.mp hd).2 (mem_filter.mp (mem_filter.mp hy).1).2).1.symm

noncomputable def atom (v : Finset α) (s i : ℕ) (d : Finset α) : ℝ :=
  ((extensions H v d i).card : ℝ) / v.card.choose (s+i)

theorem level_sum (v : Finset α) (s i : ℕ) :
    (∑ d ∈ voidSets H v s, atom H v s i d) = levelProb H v (s+i) i := by
  have hc := level_disintegrate H v s i (fun _ => (1 : ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one] at hc
  unfold levelProb atom
  simp only [div_eq_mul_inv, ← sum_mul, hc]

noncomputable def target (v : Finset α) (s : ℕ) (z w : ℝ) (_d : Finset α) : ℝ :=
  w * (1 / (v.card.choose s : ℝ) / z)

theorem target_sum (v : Finset α) (s : ℕ) (z w : ℝ) :
    (∑ d ∈ voidSets H v s, target v s z w d) = w * (voidMass H v s / z) := by
  unfold target voidMass
  rw [sum_const, nsmul_eq_mul]
  ring

/-- An aggregate error budget for extension counts. It remains meaningful
when the void family is empty. -/
def Budget (v : Finset α) (s i : ℕ) (z w e : ℝ) : Prop :=
  (∑ d ∈ voidSets H v s, |atom H v s i d - target v s z w d|) ≤
    e * (w * (voidMass H v s / z)) + e*w

variable {v : Finset α} {s i : ℕ} {z w e : ℝ}

theorem budget_split (good : Finset α → Prop) [DecidablePred good]
    (hz : 0 < z) (hw : 0 ≤ w) (he : 0 ≤ e)
    (hg : ∀ d ∈ voidSets H v s, good d →
      |atom H v s i d - target v s z w d| ≤ e * target v s z w d)
    (hb : (∑ d ∈ (voidSets H v s).filter (fun d => ¬ good d),
      (atom H v s i d + target v s z w d)) ≤ e*w) :
    Budget H v s i z w e := by
  unfold Budget
  rw [← target_sum]
  exact split_error _ _ _ good he (by intros; unfold atom; positivity)
    (by intros; unfold target; positivity) hg hb

theorem budget_levels (h : Budget H v s i z w e) :
    w * ((1-e)*(voidMass H v s/z)-e) ≤ levelProb H v (s+i) i ∧
    levelProb H v (s+i) i ≤ w * ((1+e)*(voidMass H v s/z)+e) := by
  have ha := (total_error _ _ _).trans h
  rw [target_sum, level_sum] at ha
  obtain ⟨l,u⟩ := abs_le.mp ha
  constructor <;> linarith

theorem void_from_extensions {j T : ℕ} (ht : 1 ≤ T) (htj : T ≤ j)
    (hv : j+T ≤ v.card) (hz : 0 < z) (he : 0 ≤ e) (hs : e ≤ 1/8)
    (W : ℕ → ℝ) (hw : ∀ i ≤ T, 0 ≤ W i)
    (wlo : 1-e ≤ ∑ i ∈ range (T+1), W i) (whi : (∑ i ∈ range (T+1), W i) ≤ 1)
    (tail : 1-e ≤ ∑ i ∈ range (T+1), levelProb H v j i)
    (small : (T : ℝ) / ((j-T : ℕ) + 1 : ℝ) * (2*W 1/z) ≤ e)
    (budget : ∀ r, j-T ≤ r → r ≤ j+T → ∀ k ≤ T,
      (r+k = j+T ∨ r+k = j ∨ (r ≤ j ∧ k = 1)) → Budget H v r k z (W k) e) :
    |voidMass H v j/z - 1| ≤ 8*e := by
  apply void_from_sparse_levels H ht htj hv hz he hs W hw wlo whi tail small
  · intro k hk
    have h := (budget_levels H (budget (j+T-k) (by omega) (by omega) k hk (by omega))).1
    rw [Nat.sub_add_cancel (show k ≤ j+T by omega)] at h
    exact h
  · intro r a b k hk h
    exact (budget_levels H (budget r a (by omega) k hk (by omega))).2

/-- Joint level probability and conditional core law from a single
aggregate extension error bound at the target level. -/
theorem conditional_from_extensions (h : Budget H v s i z w e)
    (he : 0 ≤ e) (hs : e ≤ 1/16) (hw : 0 < w)
    (base : |voidMass H v s / z - 1| ≤ 8*e) :
    0 < levelProb H v (s+i) i ∧
    |levelProb H v (s+i) i / w - 1| ≤ 11*e ∧
    (∑ d ∈ voidSets H v s, |atom H v s i d / levelProb H v (s+i) i -
      1 / ((voidSets H v s).card : ℝ)|) ≤ 6*e := by
  let r := w * (voidMass H v s/z)
  obtain ⟨a,b⟩ := abs_le.mp base
  have lo : w/2 ≤ r := by
    unfold r
    linarith [mul_le_mul_of_nonneg_left a hw.le, mul_le_mul_of_nonneg_left hs hw.le]
  have hi : r ≤ 2*w := by
    unfold r
    linarith [mul_le_mul_of_nonneg_left b hw.le, mul_le_mul_of_nonneg_left hs hw.le]
  have err := (total_error _ _ _).trans h
  rw [target_sum, level_sum] at err
  change |r - _| ≤ e*r + e*w at err
  obtain ⟨l,u⟩ := abs_le.mp err
  have bound : e*r + e*w ≤ 3*e*w := by linarith [mul_le_mul_of_nonneg_left hi he]
  have pos : 0 < levelProb H v (s+i) i := by
    linarith [mul_le_mul_of_nonneg_left hs hw.le]
  refine ⟨pos, ?_, ?_⟩
  · rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hw, div_le_iff₀ hw]
    unfold r at *
    constructor <;> linarith [mul_le_mul_of_nonneg_left a hw.le, mul_le_mul_of_nonneg_left b hw.le]
  · have hp : 0 < ∑ d ∈ voidSets H v s, atom H v s i d := by rwa [level_sum]
    have hr : 0 < ∑ d ∈ voidSets H v s, target v s z w d := by
      rw [target_sum]
      change 0 < r
      linarith
    have norm := normalized_error _ _ _ (by intros; unfold atom; positivity) hp hr
    have eq : ∀ d, target v s z w d / (∑ x ∈ voidSets H v s, target v s z w x) =
        1 / ((voidSets H v s).card : ℝ) := by
      intro d
      unfold target at hr ⊢
      rw [sum_const, nsmul_eq_mul] at hr ⊢
      rw [div_eq_div_iff hr.ne' (left_ne_zero_of_mul hr.ne')]
      ring
    simp only [eq, level_sum] at norm
    refine norm.trans ?_
    rw [div_le_iff₀ hr, target_sum]
    change _ ≤ 6*e*r
    change _ ≤ e*r+e*w at h
    linarith [mul_le_mul_of_nonneg_left lo he]

end Conditioning
