import GridConditioning
import Mathlib.Tactic.LinearCombination

namespace Conditioning.Square
open Finset RandomGrid

variable {n : ℕ} {x y z t : Point n} {s : Finset (Point n)}

def punctured (x y : Point n) : Finset (Point n) :=
  univ.filter fun z => z ≠ x ∧ det x y z = 0

def linesAt (x : Point n) := (univ.erase x).image (punctured x)

@[simp] theorem on_line : z ∈ punctured x y ↔ z ≠ x ∧ det x y z = 0 := by
  simp [punctured]

theorem same_direction (hy : y ≠ x) (hz : det x y z = 0) (ht : det x y t = 0) :
    det x z t = 0 := by
  by_cases ha : (y.1.val : ℤ) = x.1.val
  · have hb : (y.2.val : ℤ) ≠ x.2.val := by
      intro h
      exact hy (Prod.ext (Fin.ext (by exact_mod_cast ha)) (Fin.ext (by exact_mod_cast h)))
    apply (mul_eq_zero.mp (show ((y.2.val : ℤ) - x.2.val) * det x z t = 0 from by
      unfold det at *
      linear_combination ((z.2.val : ℤ) - x.2.val) * ht - ((t.2.val : ℤ) - x.2.val) * hz)).resolve_left
    exact sub_ne_zero.mpr hb
  · apply (mul_eq_zero.mp (show ((y.1.val : ℤ) - x.1.val) * det x z t = 0 from by
      unfold det at *
      linear_combination ((z.1.val : ℤ) - x.1.val) * ht - ((t.1.val : ℤ) - x.1.val) * hz)).resolve_left
    exact sub_ne_zero.mpr ha

theorem through (hy : y ≠ x) : y ∈ punctured x y :=
  on_line.mpr ⟨hy, by unfold det; ring⟩

theorem line_unique {L : Finset (Point n)} (hl : L ∈ linesAt x) (hz : z ∈ L) :
    L = punctured x z := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hl
  obtain ⟨hne,hd⟩ := on_line.mp hz
  ext t
  rw [on_line,on_line]
  exact and_congr_right fun _ => ⟨same_direction (mem_erase.mp hy).1 hd,
    same_direction hne (by unfold det at *; linear_combination -hd)⟩

theorem partition (x : Point n) :
    (linesAt x).biUnion id = univ.erase x ∧
    ∀ L ∈ linesAt x, ∀ K ∈ linesAt x, L ≠ K → Disjoint L K := by
  constructor
  · ext y
    rw [mem_biUnion,mem_erase]
    constructor
    · rintro ⟨L,hL,hy⟩
      obtain ⟨z,_,rfl⟩ := mem_image.mp hL
      exact ⟨(on_line.mp hy).1,mem_univ _⟩
    · intro h
      exact ⟨_,mem_image_of_mem _ (mem_erase.mpr h),through h.1⟩
  · intro L hl K hk h
    exact disjoint_left.mpr fun _ hy hz => h ((line_unique hl hy).trans (line_unique hk hz).symm)

theorem incident : x ∈ core (triples n) s ↔
    x ∈ s ∧ ∃ y ∈ s, ∃ z ∈ s, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ det x y z = 0 := by
  classical
  constructor
  · intro h
    obtain ⟨hx,e,he,hs,hx'⟩ := mem_filter.mp h
    have bad := (mem_filter.mp he).2
    unfold RandomGrid.Legal at bad
    push_neg at bad
    obtain ⟨a,ha,b,hb,c,hc,hab,hbc,hac,hd⟩ := bad
    have eq : ({a,b,c} : Finset _) = e :=
      eq_of_subset_of_card_le (insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc)))
        (by simpa [hab,hbc,hac] using triple_rank e he)
    rw [← eq] at hx'
    simp only [mem_insert,mem_singleton] at hx'
    refine ⟨hx,?_⟩
    rcases hx' with rfl | rfl | rfl
    · exact ⟨b,hs hb,c,hs hc,hab,hbc,hac,hd⟩
    · exact ⟨a,hs ha,c,hs hc,hab.symm,hac,hbc,by unfold det at *; linear_combination -hd⟩
    · exact ⟨a,hs ha,b,hs hb,hac.symm,hab,hbc.symm,by unfold det at *; linear_combination hd⟩
  · rintro ⟨hx,y,hy,z,hz,hxy,hyz,hxz,hd⟩
    refine mem_filter.mpr ⟨hx,{x,y,z},mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨subset_univ _,by simp [hxy,hyz,hxz]⟩,?_⟩,
      insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz)),by simp⟩
    exact fun ok => ok x (by simp) y (by simp) z (by simp) hxy hyz hxz hd

def Capped (F : Finset (Finset (Point n))) (s : Finset (Point n)) :=
  ∀ L ∈ F, (s ∩ L).card ≤ 1

theorem iso_iff : x ∈ iso (triples n) s ↔ x ∈ s ∧ Capped (linesAt x) s := by
  rw [iso,mem_sdiff,incident]
  constructor
  · rintro ⟨hx,h⟩
    refine ⟨hx,?_⟩
    intro L hl
    apply card_le_one.mpr
    intro y hy z hz
    obtain ⟨hys,hyl⟩ := mem_inter.mp hy
    obtain ⟨hzs,hzl⟩ := mem_inter.mp hz
    have he := line_unique hl hyl
    rw [he] at hyl hzl
    exact Classical.byContradiction fun hne => h ⟨hx,y,hys,z,hzs,(on_line.mp hyl).1.symm,hne,
      (on_line.mp hzl).1.symm,(on_line.mp hzl).2⟩
  · rintro ⟨hx,h⟩
    refine ⟨hx,?_⟩
    rintro ⟨_,y,hy,z,hz,hxy,hyz,hxz,hd⟩
    have hl : punctured x y ∈ linesAt x :=
      mem_image_of_mem _ (mem_erase.mpr ⟨hxy.symm,mem_univ _⟩)
    exact hyz (card_le_one.mp (h _ hl) y (mem_inter.mpr ⟨hy,through hxy.symm⟩)
      z (mem_inter.mpr ⟨hz,on_line.mpr ⟨hxz.symm,hd⟩⟩))

theorem capped_congr {F : Finset (Finset (Point n))} {a b : Finset (Point n)}
    (h : ∀ L ∈ F, a ∩ L = b ∩ L) : Capped F a ↔ Capped F b := by
  unfold Capped
  exact forall_congr' fun L => forall_congr' fun hl => by rw [h L hl]

theorem cap_insert : Capped (linesAt x) (insert x s) ↔ Capped (linesAt x) s := by
  apply capped_congr
  intro L hl
  obtain ⟨y,_,rfl⟩ := mem_image.mp hl
  ext z
  by_cases hz : z = x <;> simp [hz]

theorem available_iff : x ∈ available (triples n) univ s ↔ x ∉ s ∧ Capped (linesAt x) s := by
  simp [available,iso_iff,cap_insert]

theorem loss_iff (hx : x ∈ available (triples n) univ s) (hy : y ∉ s) (hne : y ≠ x) :
    x ∉ available (triples n) univ (insert y s) ↔ (s ∩ punctured x y).card = 1 := by
  obtain ⟨hxs,hcap⟩ := available_iff.mp hx
  have hl : punctured x y ∈ linesAt x := mem_image_of_mem _ (mem_erase.mpr ⟨hne,mem_univ _⟩)
  have hc := hcap _ hl
  have he : ((insert y s) ∩ punctured x y).card = (s ∩ punctured x y).card + 1 := by
    rw [show insert y s ∩ punctured x y = insert y (s ∩ punctured x y) by
          ext z; by_cases hz : z = y <;> simp [hz,through hne],
        card_insert_of_not_mem (by simp [hy])]
  constructor
  · intro h
    refine Classical.byContradiction fun bad => ?_
    apply h
    refine available_iff.mpr ⟨by simp [hne.symm,hxs],?_⟩
    intro L hL
    by_cases hyl : y ∈ L
    · rw [line_unique hL hyl,he]; omega
    · rw [show insert y s ∩ L = s ∩ L by ext z; by_cases hz : z = y <;> simp [hz,hyl]]
      exact hcap _ hL
  · intro h ha
    have := (available_iff.mp ha).2 _ hl
    omega

open scoped Classical

variable {a b : Finset (Point n)}

theorem split_mass (p : ℝ) (h : Disjoint a b)
    (P Q R : Finset (Point n) → Prop)
    [DecidablePred P] [DecidablePred Q] [DecidablePred R]
    (test : ∀ u ⊆ a, ∀ v ⊆ b, R (u ∪ v) ↔ P u ∧ Q v) :
    (∑ s ∈ (a ∪ b).powerset.filter R, bernWeight (a ∪ b) p s) =
    (∑ u ∈ a.powerset.filter P, bernWeight a p u) *
    (∑ v ∈ b.powerset.filter Q, bernWeight b p v) := by
  have left : ∀ u ⊆ a, ∀ v ⊆ b, (u ∪ v) ∩ a = u := by
    intro u hu v hv
    rw [union_inter_distrib_right,inter_eq_left.mpr hu,
      disjoint_iff_inter_eq_empty.mp (h.symm.mono_left hv),union_empty]
  have right : ∀ u ⊆ a, ∀ v ⊆ b, (u ∪ v) ∩ b = v := by
    intro u hu v hv
    rw [union_inter_distrib_right,inter_eq_left.mpr hv,
      disjoint_iff_inter_eq_empty.mp (h.mono_left hu),empty_union]
  symm
  rw [sum_mul_sum,← sum_product']
  apply sum_bij (fun w _ => w.1 ∪ w.2)
  · intro w hw
    simp only [mem_product,mem_filter,mem_powerset] at hw ⊢
    exact ⟨union_subset_union hw.1.1 hw.2.1,(test _ hw.1.1 _ hw.2.1).mpr ⟨hw.1.2,hw.2.2⟩⟩
  · intro w hw z hz he
    simp only [mem_product,mem_filter,mem_powerset] at hw hz
    apply Prod.ext
    · exact (left _ hw.1.1 _ hw.2.1).symm.trans (he.symm ▸ left _ hz.1.1 _ hz.2.1)
    · exact (right _ hw.1.1 _ hw.2.1).symm.trans (he.symm ▸ right _ hz.1.1 _ hz.2.1)
  · intro s hs
    simp only [mem_filter,mem_powerset] at hs
    have he : (s ∩ a) ∪ (s ∩ b) = s := by
      rw [← inter_union_distrib_left,inter_eq_left.mpr hs.1]
    have ht := (test (s ∩ a) inter_subset_right (s ∩ b) inter_subset_right).mp (by rw [he]; exact hs.2)
    refine ⟨(s ∩ a,s ∩ b),?_,he⟩
    simp only [mem_product,mem_filter,mem_powerset]
    exact ⟨⟨inter_subset_right,ht.1⟩,⟨inter_subset_right,ht.2⟩⟩
  · intro w hw
    simp only [mem_product,mem_filter,mem_powerset] at hw
    have h₁ := card_le_card hw.1.1
    have h₂ := card_le_card hw.2.1
    unfold bernWeight
    rw [card_union_of_disjoint h,card_union_of_disjoint (h.mono hw.1.1 hw.2.1),
      show a.card + b.card - (w.1.card + w.2.card) =
        a.card - w.1.card + (b.card - w.2.card) by omega,pow_add,pow_add]
    ring

noncomputable def factor (p : ℝ) (k : ℕ) := (1-p)^k + k*p*(1-p)^(k-1)

theorem one_mass (p : ℝ) (L : Finset (Point n)) :
    (∑ s ∈ L.powerset.filter (fun u => u.card ≤ 1), bernWeight L p s) = factor p L.card := by
  have he : L.powerset.filter (fun u => u.card ≤ 1) =
      insert ∅ (L.image fun y => ({y} : Finset _)) := by
    ext u
    simp only [mem_filter,mem_powerset,mem_insert,mem_image]
    constructor
    · rintro ⟨hu,hc⟩
      rcases Nat.eq_zero_or_pos u.card with h | h
      · exact Or.inl (card_eq_zero.mp h)
      obtain ⟨y,rfl⟩ := card_eq_one.mp (show u.card = 1 by omega)
      exact Or.inr ⟨y,hu (mem_singleton_self _),rfl⟩
    · rintro (rfl | ⟨y,hy,rfl⟩) <;> simp_all
  rw [he,sum_insert (by simp),sum_image (by intro y _ z _ h; simpa using h)]
  simp [bernWeight,factor,mul_assoc]

theorem cap_mass (p : ℝ) (F : Finset (Finset (Point n)))
    (hd : ∀ L ∈ F, ∀ K ∈ F, L ≠ K → Disjoint L K) :
    (∑ s ∈ (F.biUnion id).powerset.filter (Capped F), bernWeight (F.biUnion id) p s) =
      ∏ L ∈ F, factor p L.card := by
  induction F using Finset.induction_on with
  | empty =>
    have h : Capped (∅ : Finset (Finset (Point n))) ∅ := by simp [Capped]
    simp [filter_singleton,h,bernWeight]
  | @insert L F hl ih =>
    have hh : Disjoint L (F.biUnion id) := by
      apply disjoint_left.mpr
      intro y hy hz
      obtain ⟨K,hk,hyk⟩ := mem_biUnion.mp hz
      exact disjoint_left.mp (hd L (mem_insert_self _ _) K (mem_insert_of_mem hk)
        (by rintro rfl; contradiction)) hy hyk
    have hF := ih (fun A ha B hb => hd A (mem_insert_of_mem ha) B (mem_insert_of_mem hb))
    rw [biUnion_insert,prod_insert hl,← hF,← one_mass]
    refine split_mass p hh (fun u => u.card ≤ 1) (Capped F) (Capped (insert L F)) ?_
    intro u hu v hv
    have h1 : (u ∪ v) ∩ L = u := by
      rw [union_inter_distrib_right,inter_eq_left.mpr hu,
        disjoint_iff_inter_eq_empty.mp (hh.symm.mono_left hv),union_empty]
    have h2 : Capped F (u ∪ v) ↔ Capped F v := by
      apply capped_congr
      intro K hk
      have hk' : K ⊆ F.biUnion id := fun y hy => mem_biUnion.mpr ⟨K,hk,hy⟩
      rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp (hh.mono hu hk'),empty_union]
    simp only [Capped] at h2 ⊢
    rw [forall_mem_insert,h1,h2]

theorem site_mass (p : ℝ) (x : Point n) :
    (∑ s ∈ (univ : Finset (Point n)).powerset.filter (fun s => x ∈ iso (triples n) s),
      bernWeight univ p s) = p * ∏ L ∈ linesAt x, factor p L.card := by
  obtain ⟨he,hd⟩ := partition x
  have eq : ({x} : Finset _) ∪ (linesAt x).biUnion id = univ := by
    ext y; by_cases hy : y = x <;> simp [he,hy]
  have h : Disjoint ({x} : Finset _) ((linesAt x).biUnion id) := by simp [he]
  have step := split_mass p h (fun u => x ∈ u) (Capped (linesAt x))
    (fun s => x ∈ iso (triples n) s) (by
      intro u hu v hv
      have hx : x ∉ v := fun hy => disjoint_left.mp h (mem_singleton_self _) (hv hy)
      by_cases hxu : x ∈ u
      · have hux := Subset.antisymm hu (singleton_subset_iff.mpr hxu)
        have heq : ({x} : Finset _) ∪ v = insert x v := by ext; simp
        simp [hux,heq,iso_iff,cap_insert]
      · simp [iso_iff,hxu,hx])
  rw [eq,cap_mass p _ hd] at step
  have hs : ({x} : Finset _).powerset.filter (fun u => x ∈ u) = {{x}} := by
    ext u
    simp only [mem_filter,mem_powerset,mem_singleton]
    exact ⟨fun h => Subset.antisymm h.1 (singleton_subset_iff.mpr h.2),by rintro rfl; simp⟩
  rw [step,hs,sum_singleton]
  simp [bernWeight]

theorem isolate_mean (n : ℕ) (p : ℝ) :
    (∑ s ∈ (univ : Finset (Point n)).powerset,
      ((iso (triples n) s).card : ℝ) * bernWeight univ p s) =
    ∑ x : Point n, p * ∏ L ∈ linesAt x, factor p L.card := by
  simp_rw [← site_mass, sum_filter]
  rw [sum_comm (s := (univ : Finset (Point n)))]
  apply sum_congr rfl
  intro s _
  rw [← sum_filter,show univ.filter (fun x => x ∈ iso (triples n) s) = iso (triples n) s by
    ext; simp,sum_const,nsmul_eq_mul]

end Conditioning.Square
