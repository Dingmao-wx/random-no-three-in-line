import LastVisit

/-! Simultaneous nesting of all future isolate sets, for arbitrary hypergraphs. -/
namespace Conditioning.Arrival
open Finset Slices
noncomputable section
open scoped Classical
variable {α : Type*} [Fintype α] [DecidableEq α] {i j m : ℕ}

variable (H : Finset (Finset α))

def NestedFrom (σ : Ranking α) (j : ℕ) : Prop :=
  ∀ a b : ℕ, j ≤ a → a ≤ b → iso H (firstSet σ b) ⊆ iso H (firstSet σ a)

def failure (j : ℕ) :=
  expect (fun σ : Ranking α => if NestedFrom H σ j then (0:ℝ) else 1)

theorem birth_witness (σ : Ranking α) {x : α} {a b : ℕ} (hab : a ≤ b)
    (hx : x ∈ iso H (firstSet σ b)) (ha : x ∉ iso H (firstSet σ a)) :
    a ≤ (σ x).val ∧ 1 ≤ birth H σ (σ x).val := by
  obtain ⟨hs,hc⟩ := mem_sdiff.mp hx
  have hh {k : ℕ} (hl : (σ x).val < k) (hu : k ≤ b) : x ∈ iso H (firstSet σ k) :=
    mem_sdiff.mpr ⟨prefix_mem.mpr hl,fun hm => hc (core_mono H (prefix_mono σ hu) hm)⟩
  refine ⟨le_of_not_gt fun h => ha (hh h hab),?_⟩
  unfold birth score
  refine le_trans ?_ (single_le_sum (fun _ _ => by split <;> norm_num)
    (hh (Nat.lt_succ_self _) (Nat.succ_le_of_lt (prefix_mem.mp hs))))
  simp

theorem nested_criterion (σ : Ranking α) (j : ℕ) :
    NestedFrom H σ j ↔ ∀ i ∈ Ico j (Fintype.card α), birth H σ i = 0 := by
  constructor
  · intro h i hi
    apply sum_eq_zero
    intro x hx
    have ht := prefix_mem.mp (mem_sdiff.mp
      (h i (i+1) (mem_Ico.mp hi).1 (Nat.le_succ i) hx)).1
    exact if_neg ht.ne
  · intro h a b hja hab x hx
    by_contra hn
    obtain ⟨ht,hb⟩ := birth_witness H σ hab hx hn
    rw [h _ (mem_Ico.mpr ⟨hja.trans ht,(σ x).isLt⟩)] at hb
    norm_num at hb

theorem failure_bound (j : ℕ) : 0 ≤ failure H j ∧ failure H j ≤ future H j := by
  constructor
  · exact div_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) (by positivity)
  have he : expect (fun σ : Ranking α => ∑ i ∈ Ico j (Fintype.card α), birth H σ i) =
      future H j := by
    rw [expect_sum _ (birth H),future]
    exact sum_congr rfl fun i hi => birth_rate H (mem_Ico.mp hi).2
  rw [← he]
  apply expect_mono
  intro σ
  split
  · exact sum_nonneg fun _ _ => birth_nn H σ _
  · rename_i hn
    unfold NestedFrom at hn
    push_neg at hn
    obtain ⟨a,b,hja,hab,hn⟩ := hn
    obtain ⟨x,hx,ha⟩ := not_subset.mp hn
    obtain ⟨ht,hb⟩ := birth_witness H σ hab hx ha
    exact hb.trans (single_le_sum (fun i _ => birth_nn H σ i)
      (mem_Ico.mpr ⟨hja.trans ht,(σ x).isLt⟩))

end
end Conditioning.Arrival
