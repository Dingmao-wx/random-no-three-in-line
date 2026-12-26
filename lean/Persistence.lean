import ConditioningMass
import Mathlib.Data.Finset.Sigma

namespace Conditioning
open Finset
variable {α : Type*} [DecidableEq α] (H : Finset (Finset α))

def available (v d : Finset α) :=
  (v \ d).filter fun x => x ∈ iso H (insert x d)

def Stable (d y : Finset α) := ∀ z ⊆ y, core H (d ∪ z) = d ∪ z

theorem core_mono {s t : Finset α} (h : s ⊆ t) : core H s ⊆ core H t := by
  intro x hx
  obtain ⟨_, e, he, hs, hxe⟩ := mem_filter.mp hx
  exact edge_sub H he (hs.trans h) hxe

theorem available_anti (v : Finset α) {s t : Finset α} (h : s ⊆ t) :
    available H v t ⊆ available H v s := by
  intro x hx
  obtain ⟨hv, hi⟩ := mem_filter.mp hx
  obtain ⟨hv, ht⟩ := mem_sdiff.mp hv
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hv, fun a => ht (h a)⟩,
    mem_sdiff.mpr ⟨mem_insert_self _ _, ?_⟩⟩
  exact fun a => (mem_sdiff.mp hi).2 (core_mono H (insert_subset_insert x h) a)

theorem stable_iff {d v y : Finset α} (hd : core H d = d) (hy : y ⊆ v \ d) :
    Stable H d y ↔ y ⊆ (v \ d) \ available H v d := by
  constructor
  · intro h x hx
    refine mem_sdiff.mpr ⟨hy hx, fun a => ?_⟩
    have hs := h {x} (singleton_subset_iff.mpr hx)
    rw [show d ∪ {x} = insert x d by ext; simp [or_comm]] at hs
    exact (mem_sdiff.mp (mem_filter.mp a).2).2 (by rw [hs]; simp)
  · intro h z hz
    refine Subset.antisymm (core_sub H _) ?_
    intro x hx
    rcases mem_union.mp hx with a | a
    · exact core_mono H subset_union_left (show x ∈ core H d by rwa [hd])
    · have hs : insert x d ⊆ d ∪ z :=
        insert_subset (mem_union_right _ a) subset_union_left
      refine core_mono H hs ?_
      apply Classical.byContradiction
      intro hn
      exact (mem_sdiff.mp (h (hz a))).2 (mem_filter.mpr
        ⟨hy (hz a), mem_sdiff.mpr ⟨mem_insert_self _ _, hn⟩⟩)

open Classical in
theorem stable_count {d v : Finset α} (hd : core H d = d) (k : ℕ) :
    (((v \ d).powersetCard k).filter (Stable H d)).card =
      ((v \ d).card - (available H v d).card).choose k := by
  have sub : available H v d ⊆ v \ d := filter_subset _ _
  have eq : ((v \ d).powersetCard k).filter (Stable H d) =
      ((v \ d) \ available H v d).powersetCard k := by
    ext y
    rw [mem_filter, mem_powersetCard, mem_powersetCard]
    exact ⟨fun h => ⟨(stable_iff H hd h.1.1).mp h.2, h.1.2⟩,
      fun h => ⟨⟨h.1.trans sdiff_subset, h.2⟩, (stable_iff H hd
        (h.1.trans sdiff_subset)).mpr h.1⟩⟩
  rw [eq, card_powersetCard, card_sdiff sub]

theorem avoid_bound (n u k : ℕ) (hu : u ≤ n) :
    (n-u).choose k * n + n.choose k * k * u ≥ n.choose k * n := by
  cases k with
  | zero => simp
  | succ k =>
    induction u with
    | zero => simp
    | succ u ih =>
      have hi := ih (by omega)
      have h : (n-u).choose (k+1) =
          (n-(u+1)).choose k + (n-(u+1)).choose (k+1) := by
        conv => lhs; rw [show n-u = n-(u+1)+1 by omega, Nat.choose_succ_succ]
      rw [h, Nat.add_mul] at hi
      have hle : (n-(u+1)).choose k * n ≤ n.choose (k+1) * (k+1) := by
        have hm := Nat.mul_le_mul_left n (Nat.choose_le_choose k
          (show n-(u+1) ≤ n-1 by omega))
        have he := Nat.succ_mul_choose_eq (n-1) k
        rw [show (n-1).succ = n by omega] at he
        rw [Nat.mul_comm, ← he]
        exact hm
      rw [Nat.mul_succ (n.choose (k+1) * (k+1))]
      omega

def voidSets (v : Finset α) (j : ℕ) :=
  (v.powersetCard j).filter fun d => core H d = d

/-- Count stable pairs from any subfamily of void starts by their endpoints. -/
theorem endpoint_pairs {v : Finset α} {j : ℕ} (k : ℕ) {G : Finset (Finset α)}
    (hG : G ⊆ voidSets H v j) :
    (∑ d ∈ G, (v.card-j-(available H v d).card).choose k) ≤
    (voidSets H v (j+k)).card * (j+k).choose j := by
  classical
  let A := G.sigma fun d => ((v \ d).powersetCard k).filter (Stable H d)
  let B := (voidSets H v (j+k)).sigma fun s => s.powersetCard j
  have ha : A.card = ∑ d ∈ G, (v.card-j-(available H v d).card).choose k := by
    unfold A
    rw [card_sigma]
    apply sum_congr rfl
    intro d hd
    obtain ⟨hd, hc⟩ := mem_filter.mp (hG hd)
    obtain ⟨hv, hj⟩ := mem_powersetCard.mp hd
    rw [stable_count H hc, card_sdiff hv, hj]
  have hb : B.card = (voidSets H v (j+k)).card * (j+k).choose j := by
    unfold B
    rw [card_sigma, ← smul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro s hs
    rw [card_powersetCard, (mem_powersetCard.mp (mem_filter.mp hs).1).2]
  rw [← ha, ← hb]
  refine card_le_card_of_injOn (fun p => ⟨p.1 ∪ p.2, p.1⟩) ?_ ?_
  · rintro ⟨d,y⟩ h
    obtain ⟨hd, hy⟩ := mem_sigma.mp h
    obtain ⟨hv,hj⟩ := mem_powersetCard.mp (mem_filter.mp (hG hd)).1
    obtain ⟨hy, hs⟩ := mem_filter.mp hy
    obtain ⟨hsub,hk⟩ := mem_powersetCard.mp hy
    have dis : Disjoint d y := disjoint_left.mpr fun _ a b => (mem_sdiff.mp (hsub b)).2 a
    refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨union_subset hv (hsub.trans sdiff_subset), ?_⟩, hs y Subset.rfl⟩,
      mem_powersetCard.mpr ⟨subset_union_left, hj⟩⟩
    exact (card_union_of_disjoint dis).trans (congrArg₂ Nat.add hj hk)
  · let back : (Σ _ : Finset α, Finset α) → (Σ _ : Finset α, Finset α) :=
      fun p => ⟨p.2, p.1 \ p.2⟩
    have inv : ∀ p ∈ A, back ⟨p.1 ∪ p.2, p.1⟩ = p := by
      rintro ⟨d,y⟩ h
      have hy : y ⊆ v \ d := (mem_powersetCard.mp
        (mem_filter.mp (mem_sigma.mp h).2).1).1
      have eq : (d ∪ y) \ d = y := by
        ext x
        rw [mem_sdiff, mem_union]
        exact ⟨fun a => a.1.resolve_left a.2, fun a => ⟨Or.inr a, (mem_sdiff.mp (hy a)).2⟩⟩
      dsimp [back]
      rw [eq]
    intro p hp q hq he
    exact (inv p hp).symm.trans ((congrArg back he).trans (inv q hq))

/-- A total availability budget suffices. The good starting family can
contain individual sets with arbitrarily high exposure. -/
theorem persistence {v : Finset α} {j k : ℕ} (hj : j < v.card) (hk : j+k ≤ v.card)
    {G : Finset (Finset α)} (hG : G ⊆ voidSets H v j)
    {e : ℝ} (budget : (k : ℝ) * (∑ d ∈ G, ((available H v d).card : ℝ)) ≤
      e * (v.card-j : ℕ) * G.card) :
    (1-e) * ((G.card : ℝ) / v.card.choose j) ≤
    ((voidSets H v (j+k)).card : ℝ) / v.card.choose (j+k) := by
  let n := v.card-j
  let b := (voidSets H v (j+k)).card
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by unfold n; omega)
  have h1 : 0 < (v.card.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hj.le
  have h2 : 0 < (v.card.choose (j+k) : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have h3 : 0 < ((j+k).choose j : ℝ) := by exact_mod_cast Nat.choose_pos (Nat.le_add_right j k)
  have key : (v.card.choose (j+k) : ℝ) * (j+k).choose j =
      (v.card.choose j : ℝ) * n.choose k := by
    exact_mod_cast (show v.card.choose (j+k) * (j+k).choose j =
      v.card.choose j * n.choose k by
        simpa [n] using Nat.choose_mul hk (Nat.le_add_right j k))
  have pair : (∑ d ∈ G, ((n-(available H v d).card).choose k : ℝ)) ≤
      (b : ℝ) * (j+k).choose j := by exact_mod_cast endpoint_pairs H k hG
  have total : (∑ _d ∈ G, (n.choose k : ℝ)*n) ≤
      ∑ d ∈ G, (((n-(available H v d).card).choose k : ℝ)*n +
        (n.choose k : ℝ)*k*(available H v d).card) := by
    apply sum_le_sum
    intro d hd
    obtain ⟨hv,he⟩ := mem_powersetCard.mp (mem_filter.mp (hG hd)).1
    have sub : available H v d ⊆ v \ d := filter_subset _ _
    have hu := card_le_card sub
    rw [card_sdiff hv, he] at hu
    exact_mod_cast avoid_bound n _ k hu
  rw [sum_const, nsmul_eq_mul, sum_add_distrib, ← sum_mul, ← mul_sum] at total
  have a := mul_le_mul_of_nonneg_right pair hn.le
  have c := mul_le_mul_of_nonneg_left budget (Nat.cast_nonneg (α := ℝ) (n.choose k))
  change _ ≤ _ * (e * (n : ℝ) * _) at c
  rw [← mul_div_assoc, div_le_div_iff₀ h1 h2]
  apply le_of_mul_le_mul_right _ (mul_pos h3 hn)
  change _ ≤ (b : ℝ) * _ * _
  have hkey := congrArg (fun z : ℝ => (1-e) * G.card * z * n) key
  dsimp at hkey
  have bound : (1-e) * G.card * (n.choose k : ℝ) * n ≤ (b : ℝ) * (j+k).choose j * n := by
    linarith
  linarith [mul_le_mul_of_nonneg_right bound h1.le]

noncomputable def voidMass (v : Finset α) (j : ℕ) : ℝ :=
  ((voidSets H v j).card : ℝ) / v.card.choose j

/-- The form used by both the forward and backward window hypotheses.
The exceptional starts are measured against the rare scale z. -/
theorem scaled_stay {v : Finset α} {j k : ℕ} (hj : j < v.card) (hk : j+k ≤ v.card)
    {G : Finset (Finset α)} (hG : G ⊆ voidSets H v j)
    {e z : ℝ} (hs : e ≤ 1) (hz : 0 < z)
    (budget : (k : ℝ) * (∑ d ∈ G, ((available H v d).card : ℝ)) ≤
      e * (v.card-j : ℕ) * G.card)
    (bad : (((voidSets H v j \ G).card : ℝ) / v.card.choose j) ≤ e*z) :
    (1-e) * (voidMass H v j / z) - e ≤ voidMass H v (j+k) / z := by
  have mass : voidMass H v j = (G.card : ℝ) / v.card.choose j +
      ((voidSets H v j \ G).card : ℝ) / v.card.choose j := by
    unfold voidMass
    rw [← add_div, ← Nat.cast_add, Nat.add_comm, card_sdiff_add_card_eq_card hG]
  have good := persistence H hj hk hG budget
  have hn := mul_le_mul_of_nonneg_left bad (sub_nonneg.mpr hs)
  have extra := mul_nonneg (sq_nonneg e) hz.le
  rw [mass, ← mul_div_assoc, sub_le_iff_le_add, div_le_iff₀ hz, add_mul, div_mul_cancel₀ _ hz.ne']
  unfold voidMass
  linarith

end Conditioning
