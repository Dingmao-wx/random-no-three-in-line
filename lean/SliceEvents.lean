import GridList
import EventComparison

/-! The conditional total variation supremum is taken separately at each attained label. -/
namespace Conditioning.Bridges
open Finset Real Stein Slices
noncomputable section
open scoped Classical
variable {α β : Type*} [Fintype α]
  (m : ℕ) (r : Finset α → ℕ) (V : Finset α → β)

def levels := ((univ : Finset α).powersetCard m).image r

def labelMass (k : ℕ) :=
  slice univ m (fun s => if r s = k then 1 else 0)

def markedMass (k : ℕ) (D : Set β) :=
  slice univ m (fun s => if r s = k ∧ V s ∈ D then 1 else 0)

def sliceTV (Q : Set β → ℝ) :=
  ∑ k ∈ levels m r, labelMass m r k *
    sSup (Set.range fun D : Set β => markedMass m r V k D / labelMass m r k - Q D)

theorem label_pos (k : ℕ) (hk : k ∈ levels m r) :
    0 < labelMass m r k := by
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hk
  have hm : m ≤ (univ : Finset α).card := by
    rw [← (mem_powersetCard.mp hs).2]
    exact card_le_card (mem_powersetCard.mp hs).1
  refine div_pos (sum_pos' (fun t _ => ?_) ⟨s,hs,?_⟩) ?_
  · split <;> norm_num
  · simp
  exact_mod_cast Nat.choose_pos hm

theorem slice_events (D : ℕ → Set β) (Q : Set β → ℝ) :
    (∑ k ∈ levels m r, (markedMass m r V k (D k) - labelMass m r k * Q (D k))) =
    slice univ m (fun s => event (D (r s)) (V s)) -
    slice univ m (fun s => Q (D (r s))) := by
  simp only [markedMass,labelMass,slice,div_mul_eq_mul_div,sum_mul,← sub_div,
    ← sum_sub_distrib,← sum_div]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro s hs
  rw [levels,sum_eq_single_of_mem (r s) (mem_image_of_mem r hs)]
  · simp [event]
  · intro k _ hk
    simp [Ne.symm hk]

theorem slice_conditional {Q : (β → ℝ) → ℝ} {e : ℝ}
    (hc : ∀ f : ℕ → β → ℝ, (∀ i t, |f i t| ≤ 1) →
      |slice univ m (fun s => f (r s) (V s)) - slice univ m (fun s => Q (f (r s)))| ≤ e) :
    sliceTV m r V (fun D => Q (event D)) ≤ e := by
  refine sum_event_sup _ (labelMass m r)
    (fun k D => markedMass m r V k D / labelMass m r k - Q (event D))
    (label_pos m r) ?_
  intro D
  have he := hc (fun i => event (D i)) (by
    intro i t
    simp only [event]
    split <;> norm_num)
  refine le_trans ?_ ((le_abs_self _).trans he)
  rw [← slice_events m r V D (fun D => Q (event D))]
  refine (sum_congr rfl fun k hk => ?_).le
  rw [mul_sub,mul_div_cancel₀ _ (label_pos m r k hk).ne']

end
end Conditioning.Bridges
