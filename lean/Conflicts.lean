import FixedLevel

namespace Conditioning
open Finset
variable {α : Type*} [DecidableEq α] (H : Finset (Finset α))

/-- Only distinct residuals that fit in the requested level matter. -/
def conflicts (v d : Finset α) (i : ℕ) :=
  (H.image fun e => e \ d).filter fun f =>
    f.Nonempty ∧ f ⊆ available H v d ∧ f.card ≤ i

theorem conflict_size {v d f : Finset α} {i : ℕ} (hf : f ∈ conflicts H v d i) :
    2 ≤ f.card := by
  obtain ⟨he,hne,hsub,_⟩ := mem_filter.mp hf
  have hp := card_pos.mpr hne
  by_contra! h
  obtain ⟨x,hx⟩ := card_eq_one.mp (show f.card = 1 by omega)
  obtain ⟨e,he,eq⟩ := mem_image.mp he
  have hm : x ∈ f := by rw [hx]; simp
  have ha := (mem_filter.mp (hsub hm)).2
  have hxe : x ∈ e := (mem_sdiff.mp (eq.symm ▸ hm : x ∈ e \ d)).1
  apply (mem_sdiff.mp ha).2
  refine edge_sub H he ?_ hxe
  intro y hy
  by_cases hd : y ∈ d
  · exact mem_insert_of_mem hd
  · have hy' : y ∈ e \ d := mem_sdiff.mpr ⟨hy,hd⟩
    rw [eq,hx] at hy'
    exact mem_insert.mpr (Or.inl (mem_singleton.mp hy'))

theorem extension_iff {v d y : Finset α} {i : ℕ} :
    y ∈ extensions H v d i ↔ y ∈ (available H v d).powersetCard i ∧
      ∀ f ∈ conflicts H v d i, ¬ f ⊆ y := by
  classical
  constructor
  · intro hy
    obtain ⟨hy,hi⟩ := mem_filter.mp hy
    obtain ⟨hv,hc⟩ := mem_filter.mp hy
    refine ⟨mem_powersetCard.mpr ⟨?_,hi⟩, ?_⟩
    · intro x hx
      have hn : x ∈ d → x ∈ y → False := fun a b => disjoint_left.mp hc.1 a b
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_powerset.mp hv hx,fun h => hn h hx⟩,
        mem_sdiff.mpr ⟨mem_insert_self _ _, ?_⟩⟩
      intro h
      obtain ⟨_,e,he,hs,hxe⟩ := mem_filter.mp h
      have hsub : insert x d ⊆ d ∪ y :=
        insert_subset (mem_union_right _ hx) subset_union_left
      exact hn (hc.2 e he (hs.trans hsub) hxe) hx
    · intro f hf hsub
      obtain ⟨hf,⟨x,hx⟩,_⟩ := mem_filter.mp hf
      obtain ⟨e,he,eq⟩ := mem_image.mp hf
      subst f
      have hs : e ⊆ d ∪ y := by
        intro a ha
        by_cases h : a ∈ d
        · exact mem_union_left _ h
        · exact mem_union_right _ (hsub (mem_sdiff.mpr ⟨ha,h⟩))
      exact (mem_sdiff.mp hx).2 (hc.2 e he hs (mem_sdiff.mp hx).1)
  · rintro ⟨hy,havoid⟩
    obtain ⟨hy,hi⟩ := mem_powersetCard.mp hy
    have sub : y ⊆ v \ d := hy.trans (filter_subset _ _)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (sub.trans sdiff_subset),
      disjoint_left.mpr (fun _ a b => (mem_sdiff.mp (sub b)).2 a), ?_⟩, hi⟩
    intro e he hs x hx
    apply Classical.byContradiction
    intro hn
    have hsub : e \ d ⊆ y := by
      intro a ha
      exact (mem_union.mp (hs (mem_sdiff.mp ha).1)).resolve_left (mem_sdiff.mp ha).2
    exact havoid (e \ d) (mem_filter.mpr ⟨mem_image.mpr ⟨e,he,rfl⟩,
      ⟨x,mem_sdiff.mpr ⟨hx,hn⟩⟩,hsub.trans hy, (card_le_card hsub).trans_eq hi⟩) hsub

def hits (u f : Finset α) (i : ℕ) :=
  (u.powersetCard i).filter fun y => f ⊆ y

theorem hits_count {u f : Finset α} {i : ℕ} (hf : f ⊆ u) (hi : f.card ≤ i) :
    (hits u f i).card = (u.card-f.card).choose (i-f.card) := by
  rw [← card_sdiff hf, ← card_powersetCard]
  refine card_bij (fun y _ => y \ f) ?_ ?_ ?_
  · intro y hy
    obtain ⟨hy,hs⟩ := mem_filter.mp hy
    obtain ⟨hu,hc⟩ := mem_powersetCard.mp hy
    refine mem_powersetCard.mpr ⟨?_,by rw [card_sdiff hs,hc]⟩
    intro a ha
    exact mem_sdiff.mpr ⟨hu (mem_sdiff.mp ha).1,(mem_sdiff.mp ha).2⟩
  · intro a ha b hb he
    exact (union_sdiff_of_subset (mem_filter.mp ha).2).symm.trans
      ((congrArg (fun z => f ∪ z) he).trans (union_sdiff_of_subset (mem_filter.mp hb).2))
  · intro z hz
    obtain ⟨hz,hc⟩ := mem_powersetCard.mp hz
    have hd : Disjoint f z := disjoint_left.mpr fun _ a b => (mem_sdiff.mp (hz b)).2 a
    exact ⟨f ∪ z, mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨union_subset hf (hz.trans sdiff_subset),by rw [card_union_of_disjoint hd,hc]; omega⟩,
      subset_union_left⟩, union_sdiff_cancel_left hd⟩

theorem rejected_eq (v d : Finset α) (i : ℕ) :
    (available H v d).powersetCard i \ extensions H v d i =
    (conflicts H v d i).biUnion (fun f => hits (available H v d) f i) := by
  ext y
  rw [mem_sdiff, extension_iff, mem_biUnion]
  constructor
  · rintro ⟨hy,h⟩
    by_contra! hn
    apply h
    exact ⟨hy,fun f hf hs => hn f hf (mem_filter.mpr ⟨hy,hs⟩)⟩
  · rintro ⟨f,hf,h⟩
    obtain ⟨hy,hs⟩ := mem_filter.mp h
    exact ⟨hy,fun bad => bad.2 f hf hs⟩

def lossCap (v d : Finset α) (i : ℕ) :=
  let n := (available H v d).card
  min (n.choose i) (∑ f ∈ conflicts H v d i, (n-f.card).choose (i-f.card))

theorem extension_bounds (v d : Finset α) (i : ℕ) :
    (extensions H v d i).card ≤ (available H v d).card.choose i ∧
    (available H v d).card.choose i ≤ (extensions H v d i).card + lossCap H v d i := by
  have sub : extensions H v d i ⊆ (available H v d).powersetCard i :=
    fun _ hy => ((extension_iff H).mp hy).1
  have hc := card_sdiff_add_card_eq_card sub
  rw [rejected_eq, card_powersetCard] at hc
  have hu := card_biUnion_le (s := conflicts H v d i)
    (t := fun f => hits (available H v d) f i)
  have he : (∑ f ∈ conflicts H v d i, (hits (available H v d) f i).card) =
      ∑ f ∈ conflicts H v d i, ((available H v d).card-f.card).choose (i-f.card) := by
    apply sum_congr rfl
    intro f hf
    obtain ⟨_,_,hs,hi⟩ := mem_filter.mp hf
    exact hits_count hs hi
  rw [he] at hu
  unfold lossCap
  dsimp only
  omega

/-- For levels zero through two, different residuals never reject
the same candidate. -/
theorem small_exact (v d : Finset α) {i : ℕ} (hi : i ≤ 2) :
    (extensions H v d i).card + (conflicts H v d i).card =
      (available H v d).card.choose i := by
  have sub : extensions H v d i ⊆ (available H v d).powersetCard i :=
    fun _ hy => ((extension_iff H).mp hy).1
  have eq : (available H v d).powersetCard i \ extensions H v d i = conflicts H v d i := by
    rw [rejected_eq]
    ext y
    rw [mem_biUnion]
    constructor
    · rintro ⟨f,hf,hy⟩
      obtain ⟨hy,hs⟩ := mem_filter.mp hy
      have hc := (mem_powersetCard.mp hy).2
      have he := eq_of_subset_of_card_le hs (by linarith [conflict_size H hf])
      rwa [← he]
    · intro hy
      obtain ⟨_,_,hs,hc⟩ := mem_filter.mp hy
      exact ⟨y,hy,mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨hs,by linarith [conflict_size H hy]⟩,Subset.rfl⟩⟩
  have hc := card_sdiff_add_card_eq_card sub
  rw [eq,card_powersetCard,add_comm] at hc
  exact hc

/-- Interval endpoints use only availability and the distinct conflict sizes. -/
noncomputable def freeMass (v : Finset α) (s i : ℕ) (d : Finset α) : ℝ :=
  ((available H v d).card.choose i : ℝ) / v.card.choose (s+i)

noncomputable def lossMass (v : Finset α) (s i : ℕ) (d : Finset α) : ℝ :=
  (lossCap H v d i : ℝ) / v.card.choose (s+i)

theorem atom_interval (v : Finset α) (s i : ℕ) (d : Finset α) :
    freeMass H v s i d - lossMass H v s i d ≤ atom H v s i d ∧
    atom H v s i d ≤ freeMass H v s i d := by
  obtain ⟨hu,hl⟩ := extension_bounds H v d i
  unfold freeMass lossMass atom
  rw [sub_le_iff_le_add, ← add_div]
  exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast hl) (by positivity),
    div_le_div_of_nonneg_right (by exact_mod_cast hu) (by positivity)⟩

noncomputable def localError (v : Finset α) (s i : ℕ) (z w : ℝ) (d : Finset α) :=
  if i ≤ 2 then
    |freeMass H v s i d - ((conflicts H v d i).card : ℝ) / v.card.choose (s+i)
      - target v s z w d|
  else max (freeMass H v s i d - target v s z w d)
    (target v s z w d - freeMass H v s i d + lossMass H v s i d)

theorem atom_error (v : Finset α) (s i : ℕ) (z w : ℝ) (d : Finset α) :
    |atom H v s i d - target v s z w d| ≤ localError H v s i z w d := by
  obtain ⟨lo,hi⟩ := atom_interval H v s i d
  unfold localError
  split_ifs with h
  · have hc : ((extensions H v d i).card : ℝ) + (conflicts H v d i).card =
        (available H v d).card.choose i := by exact_mod_cast small_exact H v d h
    unfold freeMass atom
    rw [← hc, add_div, add_sub_cancel_right]
  rw [abs_le, neg_le, neg_sub]
  exact ⟨le_max_of_le_right (by linarith),le_max_of_le_left (by linarith)⟩

theorem budget_of_conflicts {v : Finset α} {s i : ℕ} {z w e : ℝ}
    (h : (∑ d ∈ voidSets H v s, localError H v s i z w d) ≤
      e * (w * (voidMass H v s / z)) + e*w) :
    Budget H v s i z w e :=
  (sum_le_sum (fun d _ => atom_error H v s i z w d)).trans h

/-- Exceptional cores need only an upper bound on unrestricted mass. -/
theorem budget_of_good_cores {v : Finset α} {s i : ℕ} {z w e : ℝ}
    (good : Finset α → Prop) [DecidablePred good]
    (hz : 0 < z) (hw : 0 ≤ w) (he : 0 ≤ e)
    (up : ∀ d ∈ voidSets H v s, good d →
      freeMass H v s i d ≤ (1+e)*target v s z w d)
    (low : ∀ d ∈ voidSets H v s, good d →
      (1-e)*target v s z w d + lossMass H v s i d ≤ freeMass H v s i d)
    (bad : (∑ d ∈ (voidSets H v s).filter (fun d => ¬ good d),
      (freeMass H v s i d + target v s z w d)) ≤ e*w) :
    Budget H v s i z w e := by
  apply budget_split H good hz hw he
  · intro d hd hg
    obtain ⟨a,b⟩ := atom_interval H v s i d
    rw [abs_le]
    constructor <;> linarith [up d hd hg, low d hd hg]
  · exact (sum_le_sum (fun d _ => add_le_add (atom_interval H v s i d).2 le_rfl)).trans bad

def LocalTest (v : Finset α) (s i : ℕ) (z w e : ℝ) : Prop :=
  (∑ d ∈ voidSets H v s, localError H v s i z w d) ≤
    e * (w * (voidMass H v s / z)) + e*w

/-- Fixed-size void criterion free of compatible-extension counts. -/
theorem void_from_conflicts {v : Finset α} {j T : ℕ} {z e : ℝ}
    (ht : 1 ≤ T) (htj : T ≤ j) (hv : j+T ≤ v.card)
    (hz : 0 < z) (he : 0 ≤ e) (hs : e ≤ 1/8)
    (W : ℕ → ℝ) (hw : ∀ i ≤ T, 0 ≤ W i)
    (wlo : 1-e ≤ ∑ i ∈ range (T+1), W i) (whi : (∑ i ∈ range (T+1), W i) ≤ 1)
    (tail : 1-e ≤ ∑ i ∈ range (T+1), levelProb H v j i)
    (small : (T : ℝ) / ((j-T : ℕ) + 1 : ℝ) * (2*W 1/z) ≤ e)
    (test : ∀ r, j-T ≤ r → r ≤ j+T → ∀ k ≤ T,
      (r+k = j+T ∨ r+k = j ∨ (r ≤ j ∧ k = 1)) → LocalTest H v r k z (W k) e) :
    |voidMass H v j/z - 1| ≤ 8*e := by
  apply void_from_extensions H ht htj hv hz he hs W hw wlo whi tail small
  intro r a b k hk h
  exact budget_of_conflicts H (test r a b k hk h)

theorem conditional_from_conflicts {v : Finset α} {s i : ℕ} {z w e : ℝ}
    (h : LocalTest H v s i z w e)
    (he : 0 ≤ e) (hs : e ≤ 1/16) (hw : 0 < w)
    (base : |voidMass H v s / z - 1| ≤ 8*e) :
    0 < levelProb H v (s+i) i ∧
    |levelProb H v (s+i) i / w - 1| ≤ 11*e ∧
    (∑ d ∈ voidSets H v s, |atom H v s i d / levelProb H v (s+i) i -
      1 / ((voidSets H v s).card : ℝ)|) ≤ 6*e :=
  conditional_from_extensions H (budget_of_conflicts H h) he hs hw base

end Conditioning
