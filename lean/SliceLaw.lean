import SliceRoots
import SlicePool

/-! Full labelled law inequality on uniform slices (Theorem 1.2).
All probability expressions are finite sums. The norm is total absolute mass. -/
namespace SliceLaw
open Finset SliceTree
noncomputable section
open scoped Classical
variable {α β : Type*} [DecidableEq α] [Fintype β]

/-- Scalar dual bound. Only the two lower-rank hypotheses concern the hypergraph. -/
theorem test_bound (V : Finset α) (A : β → Finset α) (W : β → Finset (Finset α))
    {s r k d q l : ℕ} (hs : ∀ i, (A i).card ≤ s)
    (hr : ∀ i, ∀ e ∈ W i, e.card ≤ r)
    (hd : d ≤ k) (hk : k+q ≤ V.card) (ha : k+q-d+s ≤ l) (hl : l ≤ k+q)
    (g : Finset β → ℝ) (b : ∀ I, |g I| ≤ 1) :
    |delta q k (fun j => avg V j (fun S => g (observe A W S)))| ≤
      factor l (k+q-d) s r q * avg V d (fun S => ((observe A W S).card : ℝ)^q) := by
  let a := k+q-d
  let count := fun S => ((observe A W S).card : ℝ)^q
  have hq : q ≤ a := by unfold a; omega
  have h : a ≤ l := by unfold a; omega
  have step (F R : Finset α) (c : R.card = l) :
      |avg R q (cube (fun D => g (observe A W (F \ D))))| ≤
        factor l a s r q * avg R a (fun D => count (F \ D)) := by
    have e := pool_bound A (localW A W F) R hs (local_rank A W F hr)
      hq (ha.trans c.ge) g b
    simp only [restrict_labels,c] at e
    exact e
  have mass :
      avg V (k+q) (fun F => avg F l (fun R =>
        factor l a s r q * avg R a (fun D => count (F \ D)))) =
      factor l a s r q * avg V d count := by
    simp only [avg_mul]
    rw [sample_delete V hk hl h,show k+q-a=d by unfold a; omega]
  rw [← sample_cube V hk hl (hq.trans h) (fun S => g (observe A W S)),← mass]
  refine (abs_avg _ _ _).trans (avg_le ?_)
  intro F _
  refine (abs_avg _ _ _).trans (avg_le ?_)
  exact fun R hR => step F R (mem_powersetCard.mp hR).2

def atom (V : Finset α) (X : Finset α → Finset β) (T : Finset β) (j : ℕ) :=
  avg V j (fun S => if T = X S then 1 else 0)

def variation (V : Finset α) (X : Finset α → Finset β) (q k : ℕ) :=
  ∑ T : Finset β, |delta q k (atom V X T)|

omit [DecidableEq α] in
theorem evaluate (V : Finset α) (X : Finset α → Finset β)
    (q k : ℕ) (g : Finset β → ℝ) :
    delta q k (fun j => avg V j (fun S => g (X S))) =
      ∑ T : Finset β, g T * delta q k (atom V X T) := by
  have e (j : ℕ) : avg V j (fun S => g (X S)) =
      ∑ T : Finset β, g T * atom V X T j := by
    simp only [atom, ← avg_mul, ← avg_sum]
    apply avg_eq
    intro S _
    simp
  simp only [delta,e,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

omit [DecidableEq α] in
theorem dual (V : Finset α) (X : Finset α → Finset β)
    (q k : ℕ) (c : ℝ)
    (h : ∀ g : Finset β → ℝ, (∀ T, |g T| ≤ 1) →
      |delta q k (fun j => avg V j (fun S => g (X S)))| ≤ c) :
    variation V X q k ≤ c := by
  let g (T : Finset β) : ℝ := if 0 ≤ delta q k (atom V X T) then 1 else -1
  have b (T : Finset β) : |g T| ≤ 1 := by unfold g; split <;> simp
  have bd := h g b
  rw [evaluate] at bd
  refine le_trans ?_ ((le_abs_self _).trans bd)
  apply sum_le_sum
  intro T _
  unfold g
  split
  · rename_i p
    rw [abs_of_nonneg p,one_mul]
  · rename_i p
    rw [abs_of_neg (lt_of_not_ge p),neg_one_mul]

/-- Theorem 1.2. The input is the original rooted observation family.
    No moment, symmetry, or cancellation estimates are assumed. -/
theorem rooted_bound (V : Finset α) (A : β → Finset α) (W : β → Finset (Finset α))
    {s r k d q l : ℕ} (hs : ∀ i, (A i).card ≤ s)
    (hr : ∀ i, ∀ e ∈ W i, e.card ≤ r)
    (hd : d ≤ k) (hk : k+q ≤ V.card) (ha : k+q-d+s ≤ l) (hl : l ≤ k+q) :
    variation V (observe A W) q k ≤ factor l (k+q-d) s r q *
      avg V d (fun S => ((observe A W S).card : ℝ)^q) :=
  dual _ _ _ _ _ (test_bound V A W hs hr hd hk ha hl)

/-- The isolation specialization on any finite vertex type. -/
theorem isolation_bound [Fintype α] (V : Finset α) (H : Finset (Finset α))
    {r k d q l : ℕ} (hr : ∀ e ∈ H, e.card ≤ r+1)
    (hd : d ≤ k) (hk : k+q ≤ V.card) (ha : k+q-d+1 ≤ l) (hl : l ≤ k+q) :
    variation V (isolates H) q k ≤ factor l (k+q-d) 1 r q *
      avg V d (fun S => ((isolates H S).card : ℝ)^q) := by
  have bd := rooted_bound V (fun x => {x}) (link H)
    (fun _ => (card_singleton _).le) (link_rank H hr) hd hk ha hl
  rw [show observe (fun x => {x}) (link H) = isolates H from funext (observe_link H)] at bd
  exact bd

end
end SliceLaw
