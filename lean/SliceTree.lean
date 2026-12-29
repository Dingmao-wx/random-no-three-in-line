import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Card

/-! Bounded certificates for the coordinates that can change a family of rooted events. -/
namespace SliceTree
open Finset
variable {α β : Type*} [DecidableEq α]

def nodes (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | q + 1 => r + r * nodes r q

def Hits (W : Finset (Finset α)) (D : Finset α) : Prop :=
  ∀ e ∈ W, ∃ x ∈ e, x ∈ D

omit [DecidableEq α] in
theorem hits_mono {W : Finset (Finset α)} {D E : Finset α}
    (h : Hits W D) (sub : D ⊆ E) : Hits W E := by
  intro e he
  obtain ⟨x,hx,hd⟩ := h e he
  exact ⟨x,hx,sub hd⟩

theorem union_bound (I : Finset β) (U : β → Finset α) (b : ℕ)
    (h : ∀ i ∈ I, (U i).card ≤ b) : (I.biUnion U).card ≤ I.card * b := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _i ∈ I, b := sum_le_sum h
    _ = I.card * b := by simp

/-- A single set of coordinates covers every indispensable deletion in every
    solution obtained by adding at most q items to the current deletion set. -/
theorem cover (W : Finset (Finset α)) (r : ℕ) (hr : ∀ e ∈ W, e.card ≤ r)
    (q : ℕ) (D : Finset α) :
    ∃ U : Finset α, U.card ≤ nodes r q ∧
      ∀ E : Finset α, D ⊆ E → E.card ≤ D.card + q → Hits W E →
        ∀ y ∈ E, y ∉ D → ¬ Hits W (E.erase y) → y ∈ U := by
  classical
  induction q generalizing D with
  | zero =>
    refine ⟨∅, by simp [nodes], ?_⟩
    intro E sub le _ y hy hn
    have de := eq_of_subset_of_card_le sub (by simpa using le)
    exact (hn (de.symm ▸ hy)).elim
  | succ q ih =>
    by_cases hd : Hits W D
    · refine ⟨∅, by simp, ?_⟩
      intro E sub _ _ y _ hn fail
      apply (fail (hits_mono hd ?_)).elim
      intro z hz
      exact mem_erase.mpr ⟨fun eq => hn (eq ▸ hz), sub hz⟩
    simp only [Hits] at hd
    push_neg at hd
    obtain ⟨e,he,miss⟩ := hd
    choose U size good using fun x : α => ih (insert x D)
    refine ⟨e ∪ e.biUnion U, ?_, ?_⟩
    · refine (card_union_le _ _).trans ?_
      rw [nodes]
      exact Nat.add_le_add (hr e he) ((union_bound e U _ (fun x _ => size x)).trans
        (Nat.mul_le_mul_right _ (hr e he)))
    intro E sub le hit y hy hn fail
    obtain ⟨x,hx,xe⟩ := hit e he
    by_cases eq : y = x
    · exact mem_union_left _ (eq.symm ▸ hx)
    refine mem_union_right _ (mem_biUnion.mpr ⟨x,hx,good x E
      (insert_subset xe sub) ?_ hit y hy ?_ fail⟩)
    · rw [card_insert_of_not_mem (miss x hx)]
      omega
    · simp [eq,hn]
def Active (A : Finset α) (W : Finset (Finset α)) (D : Finset α) : Prop :=
  Disjoint A D ∧ Hits W D

def Changes (A : Finset α) (W : Finset (Finset α)) (Q : Finset α) (y : α) : Prop :=
  ∃ E ⊆ Q, y ∈ E ∧ ¬ (Active A W E ↔ Active A W (E.erase y))

theorem relevant (A : Finset α) (W : Finset (Finset α))
    (s r q : ℕ) (hs : A.card ≤ s) (hr : ∀ e ∈ W, e.card ≤ r) :
    ∃ U : Finset α, U.card ≤ s + nodes r q ∧
      ∀ Q : Finset α, Q.card ≤ q → ∀ y, Changes A W Q y → y ∈ U := by
  obtain ⟨T,sz,good⟩ := cover W r hr q ∅
  refine ⟨A ∪ T, (card_union_le _ _).trans (Nat.add_le_add hs sz), ?_⟩
  rintro Q hQ y ⟨E,sub,hy,change⟩
  by_cases ha : y ∈ A
  · exact mem_union_left _ ha
  apply mem_union_right
  have back : Active A W (E.erase y) → Active A W E := by
    rintro ⟨dis,h⟩
    refine ⟨disjoint_left.mpr ?_, hits_mono h (erase_subset _ _)⟩
    intro z hz he
    exact disjoint_left.mp dis hz (mem_erase.mpr ⟨fun eq => ha (eq ▸ hz),he⟩)
  have act : Active A W E := by
    by_contra h
    exact change ⟨fun a => (h a).elim,back⟩
  refine good E (empty_subset _) (by simpa using (card_le_card sub).trans hQ)
    act.2 y hy (by simp) ?_
  intro h
  exact change ⟨fun _ => ⟨Disjoint.mono_right (erase_subset _ _) act.1,h⟩,back⟩

/-- All relevant q-subsets of the same pool are drawn from one small set.
    I lists the roots attainable by deleting at most q pool elements. -/
theorem pool (A : β → Finset α) (W : β → Finset (Finset α))
    (s r q : ℕ) (hs : ∀ i, (A i).card ≤ s) (hr : ∀ i, ∀ e ∈ W i, e.card ≤ r)
    (R : Finset α) (I : Finset β)
    (complete : ∀ i, ∀ D ⊆ R, D.card ≤ q → Active (A i) (W i) D → i ∈ I) :
    ∃ U : Finset α, U.card ≤ I.card * (s + nodes r q) ∧
      ∀ Q ⊆ R, Q.card ≤ q → (∀ y ∈ Q, ∃ i, Changes (A i) (W i) Q y) → Q ⊆ U := by
  classical
  choose T size good using fun i => relevant (A i) (W i) s r q (hs i) (hr i)
  refine ⟨I.biUnion T, union_bound I T _ (fun i _ => size i), ?_⟩
  intro Q sub le all y hy
  obtain ⟨i,hi⟩ := all y hy
  refine mem_biUnion.mpr ⟨i,?_,good i Q le y hi⟩
  obtain ⟨E,se,_,change⟩ := hi
  have small := (card_le_card se).trans le
  by_cases act : Active (A i) (W i) E
  · exact complete i E (se.trans sub) small act
  apply complete i (E.erase y) ((erase_subset _ _).trans (se.trans sub))
    ((card_le_card (erase_subset _ _)).trans small)
  by_contra h
  exact change (iff_of_false act h)

theorem pool_count (A : β → Finset α) (W : β → Finset (Finset α))
    (s r q : ℕ) (hs : ∀ i, (A i).card ≤ s) (hr : ∀ i, ∀ e ∈ W i, e.card ≤ r)
    (R : Finset α) (I : Finset β)
    (complete : ∀ i, ∀ D ⊆ R, D.card ≤ q → Active (A i) (W i) D → i ∈ I)
    (C : Finset (Finset α))
    (cubes : ∀ Q ∈ C, Q ⊆ R ∧ Q.card = q ∧ (∀ y ∈ Q, ∃ i, Changes (A i) (W i) Q y)) :
    C.card ≤ (I.card * (s + nodes r q)) ^ q := by
  obtain ⟨U,size,good⟩ := pool A W s r q hs hr R I complete
  have sub : C ⊆ powersetCard q U := by
    intro Q h
    obtain ⟨sub,eq,all⟩ := cubes Q h
    exact mem_powersetCard.mpr ⟨good Q sub eq.le all,eq⟩
  have h := card_le_card sub
  rw [card_powersetCard] at h
  exact h.trans ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left size _))

/-- The deletion distribution need not be uniform. Each attainable label
    needs only its own activation probability lower bound. -/
theorem moment {γ : Type*} (I : Finset β) (D : Finset γ) (w : γ → ℝ)
    (hw : ∀ d ∈ D, 0 ≤ w d) (mass : ∑ d ∈ D, w d = 1)
    (f : β → γ → ℝ) (total : γ → ℝ)
    (ht : ∀ d ∈ D, ∑ i ∈ I, f i d ≤ total d)
    (hn : ∀ d ∈ D, 0 ≤ total d)
    (ρ : ℝ) (pos : 0 ≤ ρ) (low : ∀ i ∈ I, ρ ≤ ∑ d ∈ D, w d * f i d)
    (q : ℕ) : ((I.card : ℝ) * ρ)^q ≤ ∑ d ∈ D, w d * (total d)^q := by
  have h : (I.card : ℝ) * ρ ≤ ∑ d ∈ D, w d * total d := by
    calc
      _ = ∑ _i ∈ I, ρ := by simp
      _ ≤ ∑ i ∈ I, ∑ d ∈ D, w d * f i d := sum_le_sum low
      _ = ∑ d ∈ D, w d * (∑ i ∈ I, f i d) := by
        rw [sum_comm]
        simp only [mul_sum]
      _ ≤ _ := sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (ht d hd) (hw d hd)
  exact (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) pos) h q).trans
    (Real.pow_arith_mean_le_arith_mean_pow D w total hw mass hn q)

end SliceTree
