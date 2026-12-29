import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-! Detecting a nonzero signed law by a small conjunction, for Section 9. -/
namespace SliceLaw.Trade
open Finset
variable {ι α : Type*} [DecidableEq α] (U : Finset ι)
  (I : ι → Finset α) (w : ι → ℤ)

/-- Signed mass with all labels of A present and all labels of D absent. -/
def mass (A D : Finset α) : ℤ :=
  ∑ i ∈ U, if A ⊆ I i ∧ Disjoint D (I i) then w i else 0

theorem split (A D : Finset α) (x : α) :
    mass U I w A D = mass U I w (insert x A) D + mass U I w A (insert x D) := by
  unfold mass
  rw [← sum_add_distrib]
  refine sum_congr rfl ?_
  intro i _
  by_cases h : x ∈ I i <;> simp [insert_subset_iff, disjoint_insert_left, h]

theorem positive_test {A D : Finset α} (h : mass U I w A D ≠ 0) :
    ∃ B, mass U I w B ∅ ≠ 0 := by
  induction D using Finset.induction_on generalizing A with
  | empty => exact ⟨A,h⟩
  | @insert x D _ ih =>
    by_cases hz : mass U I w A D = 0
    · exact ih (A := insert x A) (by
        intro h0
        apply h
        have := split U I w A D x
        omega)
    · exact ih hz

theorem full_pattern {B : Finset α}
    (hmin : ∀ S : Finset α, S.card < B.card → mass U I w S ∅ = 0)
    (A D : Finset α) (hd : Disjoint A D) (he : A ∪ D = B) :
    |mass U I w A D| = |mass U I w B ∅| := by
  induction D using Finset.induction_on generalizing A with
  | empty =>
    simp only [union_empty] at he
    rw [he]
  | @insert x D hx ih =>
    obtain ⟨hxA,ha⟩ := disjoint_insert_right.mp hd
    have hsub : A ∪ D ⊂ B := by
      rw [← he]
      refine ⟨union_subset_union (Subset.refl _) (subset_insert _ _), ?_⟩
      intro h
      have hh := h (show x ∈ A ∪ insert x D by simp)
      simp [hxA,hx] at hh
    have hzero : mass U I w A D = 0 := by
      clear ih he hd hx hxA ha
      induction D using Finset.induction_on generalizing A with
      | empty =>
        rw [union_empty] at hsub
        exact hmin _ (card_lt_card hsub)
      | @insert y D _ ih =>
        have h1 : A ∪ D ⊂ B :=
          Finset.ssubset_of_subset_of_ssubset (union_subset_union (Subset.refl _) (subset_insert _ _)) hsub
        have h2 : insert y A ∪ D ⊂ B := by simpa [union_insert, insert_union] using hsub
        have hz := ih (A := A) h1
        have hw := ih (A := insert y A) h2
        have := split U I w A D y
        omega
    have hr := ih (insert x A) (disjoint_insert_left.mpr ⟨hx,ha⟩)
      (by simpa [insert_union, union_insert] using he)
    have hneg : mass U I w A (insert x D) = -mass U I w (insert x A) D := by
      have := split U I w A D x
      omega
    rw [hneg,abs_neg,hr]

theorem pattern_iff (B S T : Finset α) (hs : S ⊆ B) :
    S ⊆ T ∧ Disjoint (B \ S) T ↔ S = B ∩ T := by
  rw [disjoint_left]
  constructor
  · rintro ⟨ht, hd⟩
    refine Subset.antisymm (subset_inter hs ht) ?_
    intro x hx
    obtain ⟨hb,hx⟩ := mem_inter.mp hx
    by_contra hh
    exact hd (mem_sdiff.mpr ⟨hb,hh⟩) hx
  · rintro rfl
    refine ⟨inter_subset_right, ?_⟩
    intro x hx ht
    exact (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨(mem_sdiff.mp hx).1,ht⟩)

theorem projection_bound (B : Finset α) :
    ∑ S ∈ B.powerset, |mass U I w S (B \ S)| ≤ ∑ i ∈ U, |w i| := by
  unfold mass
  refine (Finset.sum_le_sum (fun S _ => abs_sum_le_sum_abs _ U)).trans ?_
  rw [sum_comm]
  refine sum_le_sum ?_
  intro i _
  rw [sum_eq_single_of_mem (B ∩ I i) (mem_powerset.mpr inter_subset_left)]
  · rw [if_pos ((pattern_iff B _ _ inter_subset_left).mpr rfl)]
  · intro S hs ne
    rw [if_neg (mt (pattern_iff B _ _ (mem_powerset.mp hs)).mp ne),abs_zero]

theorem minimum_volume {B : Finset α} (h : mass U I w B ∅ ≠ 0)
    (hmin : ∀ S : Finset α, S.card < B.card → mass U I w S ∅ = 0) :
    (2 : ℤ)^B.card ≤ ∑ i ∈ U, |w i| := by
  have hab : (1 : ℤ) ≤ |mass U I w B ∅| := by
    have hpos := abs_pos.mpr h
    omega
  calc
    _ = ∑ _S ∈ B.powerset, (1 : ℤ) := by simp
    _ ≤ ∑ S ∈ B.powerset, |mass U I w S (B \ S)| := by
      refine sum_le_sum ?_
      intro S hs
      rw [full_pattern U I w hmin S _ disjoint_sdiff (union_sdiff_of_subset (mem_powerset.mp hs))]
      exact hab
    _ ≤ _ := projection_bound U I w B

theorem small_conjunction {q : ℕ} (hq : ∑ i ∈ U, |w i| ≤ (2 : ℤ)^q)
    (hzero : mass U I w ∅ ∅ = 0) {A D : Finset α} (h : mass U I w A D ≠ 0) :
    ∃ B : Finset α, B.Nonempty ∧ B.card ≤ q ∧ mass U I w B ∅ ≠ 0 := by
  classical
  obtain ⟨B,hB⟩ := positive_test U I w h
  have hex : ∃ n : ℕ, ∃ S : Finset α, S.card = n ∧ mass U I w S ∅ ≠ 0 :=
    ⟨B.card,B,rfl,hB⟩
  obtain ⟨S,he,hn⟩ := Nat.find_spec hex
  have hmin : ∀ T : Finset α, T.card < S.card → mass U I w T ∅ = 0 := by
    intro T ht
    rw [he] at ht
    by_contra hh
    exact Nat.find_min hex ht ⟨T,rfl,hh⟩
  refine ⟨S, nonempty_iff_ne_empty.mpr ?_, ?_, hn⟩
  · rintro rfl
    exact hn hzero
  · exact (pow_le_pow_iff_right₀ (by decide : (1 : ℤ) < 2)).mp
      ((minimum_volume U I w hn hmin).trans hq)


/-- Apply the trade bound directly to the signed table of a Boolean cube.
    Repeated outcomes are allowed. The two parities have equal total mass. -/
theorem cube_detection {β : Type*} [DecidableEq β] (Q : Finset β)
    (F : Finset β → Finset α) (sign : Finset β → ℤ)
    (hu : ∀ E ∈ Q.powerset, |sign E| = 1)
    (ht : ∑ E ∈ Q.powerset, sign E = 0)
    (L A : Finset α) (hl : ∀ E ∈ Q.powerset, F E ⊆ L) (ha : A ⊆ L)
    (h : (∑ E ∈ Q.powerset, if F E = A then sign E else 0) ≠ 0) :
    ∃ B : Finset α, B.Nonempty ∧ B.card ≤ Q.card ∧
      (∑ E ∈ Q.powerset, if B ⊆ F E then sign E else 0) ≠ 0 := by
  have hq : ∑ E ∈ Q.powerset, |sign E| ≤ (2 : ℤ)^Q.card := by
    rw [sum_congr rfl hu]
    simp
  have h0 : mass Q.powerset F sign ∅ ∅ = 0 := by simpa [mass] using ht
  have hn : mass Q.powerset F sign A (L \ A) ≠ 0 := by
    unfold mass
    apply ne_of_eq_of_ne _ h
    refine sum_congr rfl ?_
    intro E he
    simp only [pattern_iff L A (F E) ha, inter_eq_right.mpr (hl E he), eq_comm (a := A)]
  obtain ⟨B,hb,hc,hnz⟩ := small_conjunction Q.powerset F sign hq h0 hn
  exact ⟨B,hb,hc,by simpa [mass] using hnz⟩

/-- D queries are replayed from the positions of affirmative answers.
    The query list is taken without repetitions, with dummy positions allowed.
    The marked positions are those querying the set to be recovered. -/
theorem replay_bound {D q : ℕ} (T : Finset (Finset α))
    (ask : Finset (Fin D) → Fin D → α)
    (trace : Finset α → Finset (Fin D))
    (hc : ∀ Q ∈ T, Q.card = q)
    (hf : ∀ Q ∈ T, Q ⊆ univ.image (ask (trace Q)))
    (hu : ∀ Q ∈ T, Set.InjOn (ask (trace Q)) {i | ask (trace Q) i ∈ Q})
    (hy : ∀ Q ∈ T, ∀ i ∈ trace Q, ask (trace Q) i ∈ Q) :
    T.card ≤ 2^q * D.choose q := by
  classical
  let marks (Q : Finset α) := univ.filter (fun i => ask (trace Q) i ∈ Q)
  let decode (M t : Finset (Fin D)) := M.image (ask t)
  have hrec (Q : Finset α) (hQ : Q ∈ T) : decode (marks Q) (trace Q) = Q := by
    ext x
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hi).2
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp (hf Q hQ h)
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,h⟩,rfl⟩
  have hm (Q : Finset α) (hQ : Q ∈ T) : (marks Q).card = q := by
    have hi : Set.InjOn (ask (trace Q)) (marks Q) := by
      intro i hi j hj he
      exact hu Q hQ (mem_filter.mp hi).2 (mem_filter.mp hj).2 he
    rw [← card_image_of_injOn hi, ← hc Q hQ]
    exact congrArg Finset.card (hrec Q hQ)
  let codes := powersetCard q (univ : Finset (Fin D))
  let block (M : Finset (Fin D)) := M.powerset.image (decode M)
  have hsub : T ⊆ codes.biUnion block := by
    intro Q hQ
    apply mem_biUnion.mpr
    refine ⟨marks Q, mem_powersetCard.mpr ⟨subset_univ _, hm Q hQ⟩, ?_⟩
    refine mem_image.mpr ⟨trace Q, mem_powerset.mpr ?_, hrec Q hQ⟩
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,hy Q hQ i hi⟩
  calc
    _ ≤ _ := card_le_card hsub
    _ ≤ ∑ M ∈ codes, (block M).card := card_biUnion_le
    _ ≤ ∑ _M ∈ codes, 2^q := by
      apply sum_le_sum
      intro M hM
      exact card_image_le.trans (by rw [card_powerset, (mem_powersetCard.mp hM).2])
    _ = _ := by simp [codes, card_powersetCard, mul_comm]

theorem parity_cancel {α : Type*} [DecidableEq α] (s : Finset α)
    (x : α) (hx : x ∉ s) (f : Finset α → ℤ)
    (h : ∀ t ⊆ s, f (insert x t) = f t) :
    ∑ t ∈ (insert x s).powerset, (-1:ℤ)^t.card * f t = 0 := by
  have hnot (t : Finset α) (ht : t ∈ s.powerset) : x ∉ t :=
    fun hm => hx (mem_powerset.mp ht hm)
  have hd : Disjoint s.powerset (s.powerset.image (insert x)) := by
    rw [disjoint_left]
    intro t ht hi
    obtain ⟨u, _, rfl⟩ := mem_image.mp hi
    exact hnot _ ht (mem_insert_self _ _)
  have hi : Set.InjOn (insert x) (s.powerset : Set (Finset α)) := by
    intro t ht u hu he
    have he' := congrArg (fun a : Finset α => a.erase x) he
    simpa only [erase_insert (hnot t ht), erase_insert (hnot u hu)] using he'
  rw [powerset_insert, sum_union hd, sum_image hi, ← sum_add_distrib]
  apply sum_eq_zero
  intro t ht
  rw [card_insert_of_not_mem (hnot t ht), h t (mem_powerset.mp ht), pow_succ]
  simp

/-- A decision procedure giving a nonzero alternating sum has a path
    that queries the whole changing set. The stability hypothesis says
    that toggling an unqueried bit does not change the transcript. -/
theorem covering_path {D : ℕ} (Q : Finset α)
    (ask : Finset (Fin D) → Fin D → α)
    (logbook : Finset α → Finset (Fin D))
    (score : Finset (Fin D) → ℤ)
    (stable : ∀ E ⊆ Q, ∀ x ∈ Q, x ∉ univ.image (ask (logbook E)) →
        logbook (insert x E) = logbook E ∧ logbook (E.erase x) = logbook E)
    (hn : (∑ E ∈ Q.powerset, (-1:ℤ)^E.card * score (logbook E)) ≠ 0) :
    ∃ E ⊆ Q, Q ⊆ univ.image (ask (logbook E)) := by
  classical
  let leaves := Q.powerset.image logbook
  let val (l : Finset (Fin D)) (E : Finset α) := if logbook E = l then score l else 0
  have hsum (E : Finset α) (hE : E ∈ Q.powerset) :
      score (logbook E) = ∑ l ∈ leaves, val l E := by
    symm
    rw [sum_eq_single_of_mem (logbook E) (mem_image_of_mem _ hE)]
    · simp [val]
    · intro l _ ne
      simp [val, Ne.symm ne]
  by_contra fail
  apply hn
  calc
    _ = ∑ E ∈ Q.powerset, ∑ l ∈ leaves, (-1:ℤ)^E.card * val l E := by
      apply sum_congr rfl
      intro E hE
      rw [hsum E hE, mul_sum]
    _ = 0 := by
      rw [sum_comm]
      apply sum_eq_zero
      intro l hl
      obtain ⟨A,hA,rfl⟩ := mem_image.mp hl
      have miss : ¬ Q ⊆ univ.image (ask (logbook A)) :=
        fun h => fail ⟨A,mem_powerset.mp hA,h⟩
      obtain ⟨x,hx,hm⟩ := not_subset.mp miss
      have he : insert x (Q.erase x) = Q := insert_erase hx
      have hv : ∀ E ⊆ Q.erase x, val (logbook A) (insert x E) = val (logbook A) E := by
        intro E hE
        have hne : x ∉ E := fun h => (mem_erase.mp (hE h)).1 rfl
        have hi : E ⊆ Q := Subset.trans hE (erase_subset _ _)
        have iff : logbook (insert x E) = logbook A ↔ logbook E = logbook A := by
          constructor
          · intro hh
            have hg := (stable (insert x E) (insert_subset_iff.mpr ⟨hx,hi⟩) x hx
              (by rw [hh]; exact hm)).2
            rw [erase_insert hne, hh] at hg
            exact hg
          · intro hh
            exact (stable E hi x hx (by rw [hh]; exact hm)).1.trans hh
        simp only [val, iff]
      have hz := parity_cancel (Q.erase x) x (by simp) (val (logbook A)) hv
      rw [he] at hz
      exact hz

/-- Joint count for a fixed test, from transcript stability and a
    nonrepeating list of probes on the changing coordinates. -/
theorem decision_bound {D q : ℕ} (T : Finset (Finset α))
    (ask : Finset (Fin D) → Fin D → α)
    (logbook : Finset α → Finset (Fin D))
    (score : Finset (Fin D) → ℤ)
    (hc : ∀ Q ∈ T, Q.card = q)
    (stable : ∀ Q ∈ T, ∀ E ⊆ Q, ∀ x ∈ Q, x ∉ univ.image (ask (logbook E)) →
        logbook (insert x E) = logbook E ∧ logbook (E.erase x) = logbook E)
    (hu : ∀ Q ∈ T, ∀ E ⊆ Q, Set.InjOn (ask (logbook E)) {i | ask (logbook E) i ∈ Q})
    (hy : ∀ Q ∈ T, ∀ E ⊆ Q, ∀ i ∈ logbook E, ask (logbook E) i ∈ E)
    (hn : ∀ Q ∈ T, (∑ E ∈ Q.powerset, (-1:ℤ)^E.card * score (logbook E)) ≠ 0) :
    T.card ≤ 2^q * D.choose q := by
  classical
  have hex : ∀ Q : Finset α, ∃ E : Finset α, Q ∈ T →
      E ⊆ Q ∧ Q ⊆ univ.image (ask (logbook E)) := by
    intro Q
    by_cases h : Q ∈ T
    · obtain ⟨E,he,hf⟩ := covering_path Q ask logbook score (stable Q h) (hn Q h)
      exact ⟨E,fun _ => ⟨he,hf⟩⟩
    · exact ⟨∅,fun h' => (h h').elim⟩
  choose input hi using hex
  apply replay_bound T ask (fun Q => logbook (input Q)) hc
  · exact fun Q h => (hi Q h).2
  · exact fun Q h => hu Q h _ (hi Q h).1
  · exact fun Q h i h' => (hi Q h).1 (hy Q h _ (hi Q h).1 i h')

end SliceLaw.Trade
