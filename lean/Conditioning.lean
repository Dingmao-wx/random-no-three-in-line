import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Finite identities for Conditioning a random subset, revision 2.
The host and edges are explicit finite sets. No probabilistic hypotheses. -/
namespace Conditioning
open Finset
variable {α : Type*} [DecidableEq α] (H : Finset (Finset α))

def core (s : Finset α) := s.filter fun x => ∃ e ∈ H, e ⊆ s ∧ x ∈ e
def iso (s : Finset α) := s \ core H s
def Legal (s : Finset α) := ∀ e ∈ H, ¬ e ⊆ s
def Best (s a : Finset α) :=
  a ⊆ s ∧ Legal H a ∧ ∀ b ⊆ s, Legal H b → b.card ≤ a.card

theorem core_sub (s : Finset α) : core H s ⊆ s := filter_subset _ _

theorem edge_sub {e s : Finset α} (he : e ∈ H) (hs : e ⊆ s) :
    e ⊆ core H s := by
  intro x hx
  exact mem_filter.mpr ⟨hs hx, e, he, hs, hx⟩

theorem core_fixed (s : Finset α) : core H (core H s) = core H s := by
  refine Subset.antisymm (core_sub H _) ?_
  intro x hx
  obtain ⟨_, e, he, hs, h⟩ := mem_filter.mp hx
  exact edge_sub H he (edge_sub H he hs) h

theorem rebuild (s : Finset α) : core H s ∪ iso H s = s :=
  union_sdiff_of_subset (core_sub H s)

/-- All edges of the extended set were already present. -/
def Compatible (d x : Finset α) := Disjoint d x ∧ ∀ e ∈ H, e ⊆ d ∪ x → e ⊆ d

theorem split (s : Finset α) : Compatible H (core H s) (iso H s) := by
  refine ⟨disjoint_sdiff, ?_⟩
  rw [rebuild]
  exact fun _ he hs => edge_sub H he hs

theorem join {d x : Finset α} (hd : core H d = d) (h : Compatible H d x) :
    core H (d ∪ x) = d ∧ iso H (d ∪ x) = x := by
  have eq : core H (d ∪ x) = d := by
    apply Subset.antisymm
    · intro y hy
      obtain ⟨_,e,he,hs,hye⟩ := mem_filter.mp hy
      exact h.2 e he hs hye
    · intro y hy
      have h' : y ∈ core H d := hd.symm ▸ hy
      obtain ⟨_,e,he,hs,hye⟩ := mem_filter.mp h'
      exact edge_sub H he (hs.trans subset_union_left) hye
  exact ⟨eq, by rw [iso, eq, union_sdiff_cancel_left h.1]⟩

open scoped Classical in
noncomputable def choices (v d : Finset α) := v.powerset.filter (Compatible H d)

def fibre (v d : Finset α) := v.powerset.filter fun s => core H s = d

/-- The exact change of variables in Section 2.1, for arbitrary weights. -/
theorem fibre_sum {M : Type*} [AddCommMonoid M] {v d : Finset α}
    (hd : core H d = d) (hv : d ⊆ v) (f : Finset α → M) :
    ∑ s ∈ fibre H v d, f s = ∑ x ∈ choices H v d, f (d ∪ x) := by
  classical
  symm
  refine sum_bij (fun x _ => d ∪ x) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    obtain ⟨h,hc⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset hv (mem_powerset.mp h)),
      (join H hd hc).1⟩
  · intro x hx y hy h
    have cx : Compatible H d x := (mem_filter.mp hx).2
    have cy : Compatible H d y := (mem_filter.mp hy).2
    exact (join H hd cx).2.symm.trans ((congrArg (iso H) h).trans (join H hd cy).2)
  · intro s hs
    obtain ⟨h,eq⟩ := mem_filter.mp hs
    refine ⟨iso H s, mem_filter.mpr ⟨mem_powerset.mpr
      (sdiff_subset.trans (mem_powerset.mp h)), ?_⟩, ?_⟩
    · rw [← eq]
      exact split H s
    · change d ∪ iso H s = s
      rw [← eq, rebuild]

/-- A legal subset may always take all isolates. -/
theorem extend {s b : Finset α} (hb : b ⊆ core H s) (ok : Legal H b) :
    Legal H (b ∪ iso H s) := by
  intro e he h
  have sub : e ⊆ s := h.trans (union_subset (hb.trans (core_sub H s)) sdiff_subset)
  apply ok e he
  intro y hy
  rcases mem_union.mp (h hy) with h' | h'
  · exact h'
  · exact False.elim ((mem_sdiff.mp h').2 (edge_sub H he sub hy))

theorem restrict {s b : Finset α} (hb : b ⊆ s) (ok : Legal H b) :
    b ∩ core H s ⊆ core H s ∧ Legal H (b ∩ core H s) ∧
    b.card ≤ (b ∩ core H s).card + (iso H s).card := by
  refine ⟨inter_subset_right, fun e he h => ok e he (h.trans inter_subset_left), ?_⟩
  have h : b ⊆ (b ∩ core H s) ∪ iso H s := by
    intro y hy
    by_cases c : y ∈ core H s
    · exact mem_union_left _ (mem_inter.mpr ⟨hy,c⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hb hy,c⟩)
  exact (card_le_card h).trans (card_union_le _ _)

/-- Deterministic maximizer family identity underlying Corollary 8. -/
theorem best_iff (s a : Finset α) :
    Best H s a ↔ ∃ b, Best H (core H s) b ∧ a = b ∪ iso H s := by
  constructor
  · rintro ⟨ha,ok,mx⟩
    obtain ⟨hb,good,le⟩ := restrict H ha ok
    have eq : a = (a ∩ core H s) ∪ iso H s := by
      apply eq_of_subset_of_card_le
      · intro y hy
        by_cases c : y ∈ core H s
        · exact mem_union_left _ (mem_inter.mpr ⟨hy,c⟩)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨ha hy,c⟩)
      · exact mx _ (union_subset (hb.trans (core_sub H s)) sdiff_subset) (extend H hb good)
    refine ⟨_, ⟨hb,good,?_⟩,eq⟩
    intro c hc legal
    have h := mx _ (union_subset (hc.trans (core_sub H s)) sdiff_subset) (extend H hc legal)
    rw [card_union_of_disjoint (Disjoint.mono_left hc disjoint_sdiff)] at h
    exact Nat.le_of_add_le_add_right (h.trans le)
  · rintro ⟨b,⟨hb,good,mx⟩,rfl⟩
    refine ⟨union_subset (hb.trans (core_sub H s)) sdiff_subset, extend H hb good, ?_⟩
    intro c hc legal
    obtain ⟨h,ok,le⟩ := restrict H hc legal
    have dis : Disjoint b (iso H s) := Disjoint.mono_left hb disjoint_sdiff
    rw [card_union_of_disjoint dis]
    exact le.trans (Nat.add_le_add_right (mx _ h ok) _)

/-- Count the fibre at a prescribed level, retaining an arbitrary mass by size.
For Bernoulli sampling use g(j) = p^j (1-p)^(v.card-j). -/
theorem level_mass {M : Type*} [AddCommMonoid M] {v d : Finset α}
    (hd : core H d = d) (hv : d ⊆ v) (k : ℕ) (g : ℕ → M) :
    (∑ s ∈ fibre H v d, if (iso H s).card = k then g s.card else 0) =
    ((choices H v d).filter fun x => x.card = k).card • g (d.card + k) := by
  classical
  rw [fibre_sum H hd hv, ← sum_const, sum_filter]
  apply sum_congr rfl
  intro x hx
  have cx : Compatible H d x := (mem_filter.mp hx).2
  rw [(join H hd cx).2, card_union_of_disjoint cx.1]
  by_cases h : x.card = k
  · simp [h]
  · simp [h]

/-- The decomposition recovers the original maximizer of the covered part. -/
theorem recover {s b : Finset α} (hb : b ⊆ core H s) :
    (b ∪ iso H s) ∩ core H s = b := by
  ext x
  constructor
  · intro h
    obtain ⟨hu,hc⟩ := mem_inter.mp h
    exact (mem_union.mp hu).elim id (fun hi => False.elim ((mem_sdiff.mp hi).2 hc))
  · intro h
    exact mem_inter.mpr ⟨mem_union_left _ h,hb h⟩

theorem best_size {s a : Finset α} (ha : Best H s a) :
    Best H (core H s) (a ∩ core H s) ∧
    a.card = (a ∩ core H s).card + (iso H s).card := by
  obtain ⟨b,hb,rfl⟩ := (best_iff H s a).mp ha
  rw [recover H hb.1]
  exact ⟨hb,card_union_of_disjoint (Disjoint.mono_left hb.1 disjoint_sdiff)⟩

/-- On a good path of Theorem 9, the next core drops at most one vertex.
The optimum therefore stays put or increases by one. -/
theorem path_step {s t a b : Finset α} (ha : Best H s a) (hb : Best H t b)
    (nested : core H t ⊆ core H s)
    (drop : (core H s \ core H t).card ≤ 1)
    (gain : (iso H t).card = (iso H s).card + 1) :
    b.card = a.card ∨ b.card = a.card + 1 := by
  obtain ⟨pa,ea⟩ := best_size H ha
  obtain ⟨pb,eb⟩ := best_size H hb
  have upper := pa.2.2 _ (pb.1.trans nested) pb.2.1
  have lower := pb.2.2 ((a ∩ core H s) ∩ core H t) inter_subset_right
    (fun e he h => pa.2.1 e he (h.trans inter_subset_left))
  have del : (a ∩ core H s) \ core H t ⊆ core H s \ core H t := by
    intro y hy
    obtain ⟨hy',hn⟩ := mem_sdiff.mp hy
    exact mem_sdiff.mpr ⟨(mem_inter.mp hy').2,hn⟩
  have hdel := (card_le_card del).trans drop
  have hcard := card_union_le ((a ∩ core H s) \ core H t)
    ((a ∩ core H s) ∩ core H t)
  rw [sdiff_union_inter] at hcard
  omega

end Conditioning
