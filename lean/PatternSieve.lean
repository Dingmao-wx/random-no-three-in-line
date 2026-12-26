import DistinctWeights
import PoissonSieve
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! Truncated Boolean inversion for bounded tests of an entire random set. -/
namespace Conditioning.Pattern
open Finset Factorial Filter Topology
noncomputable section
variable {α : Type*} [DecidableEq α] {S : Finset α} {x : α}
  {g : Finset α → ℝ} {B : ℝ}


def delta (x : α) (g : Finset α → ℝ) (S : Finset α) := g (insert x S) - g S

def coeff (g : Finset α → ℝ) (A : Finset α) :=
  ∑ T ∈ A.powerset, (-1:ℝ)^(A.card+T.card) * g T

def truncTest (g : Finset α → ℝ) (k : ℕ) (S : Finset α) :=
  ∑ A ∈ S.powerset, if A.card < k then coeff g A else 0

omit [DecidableEq α] in
theorem coeff_bound (hg : ∀ S, |g S| ≤ B) (A : Finset α) :
    |coeff g A| ≤ (2:ℝ)^A.card * B := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ B ?_).trans_eq ?_)
  · intro T _
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]; exact hg T
  · rw [nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat]

theorem coeff_insert (hx : x ∉ S) (g : Finset α → ℝ) :
    coeff g (insert x S) = coeff (delta x g) S := by
  rw [coeff,sum_powerset_insert hx,← sum_add_distrib,coeff]
  apply sum_congr rfl
  intro T ht
  have hn : x ∉ T := fun h => hx (mem_powerset.mp ht h)
  rw [card_insert_of_not_mem hx,card_insert_of_not_mem hn,delta,
    show S.card+1+T.card = S.card+T.card+1 by omega,
    show S.card+1+(T.card+1) = S.card+T.card+1+1 by omega,pow_succ _ (_+1),pow_succ]
  ring

theorem trunc_insert (hx : x ∉ S) (g : Finset α → ℝ) (k : ℕ) :
    truncTest g (k+1) (insert x S) =
      truncTest g (k+1) S + truncTest (delta x g) k S := by
  rw [truncTest,sum_powerset_insert hx]
  apply congrArg (_ + ·)
  apply sum_congr rfl
  intro T ht
  have hn : x ∉ T := fun h => hx (mem_powerset.mp ht h)
  simp only [coeff_insert hn,card_insert_of_not_mem hn,Nat.add_lt_add_iff_right]

theorem trunc_error (hg : ∀ S, |g S| ≤ B) (S : Finset α) (k : ℕ) :
    |g S - truncTest g k S| ≤ (2:ℝ)^k * B * S.card.choose k := by
  induction S using Finset.induction_on generalizing k g B with
  | empty =>
    cases k with
    | zero => simpa [truncTest] using hg ∅
    | succ k => simp [truncTest,coeff]
  | @insert x S hx ih =>
    cases k with
    | zero => simpa [truncTest] using hg (insert x S)
    | succ k =>
      have hd (T : Finset α) : |delta x g T| ≤ 2*B :=
        (abs_sub _ _).trans (by linarith [hg (insert x T),hg T])
      rw [trunc_insert hx,show g (insert x S) = g S + delta x g S by unfold delta; ring,
        add_sub_add_comm,card_insert_of_not_mem hx,Nat.choose_succ_succ,Nat.cast_add]
      refine (abs_add_le _ _).trans ((add_le_add (ih hg (k+1)) (ih hd k)).trans_eq ?_)
      rw [pow_succ]; ring

omit [DecidableEq α] in
theorem trunc_layers (S : Finset α) (g : Finset α → ℝ) (k : ℕ) :
    truncTest g k S = ∑ j ∈ range k, ∑ A ∈ S.powersetCard j, coeff g A := by
  rw [truncTest,← sum_filter]
  let D := S.powerset.filter (fun A => A.card < k)
  have hs : ∀ A ∈ D, A.card ∈ range k := fun _ h => mem_range.mpr (mem_filter.mp h).2
  rw [← sum_fiberwise_of_maps_to hs]
  apply sum_congr rfl
  intro j hj
  have he : D.filter (fun A => A.card = j) = S.powersetCard j := by
    ext A
    simp only [D,mem_filter,mem_powerset,mem_powersetCard]
    have := mem_range.mp hj
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by omega⟩,h.2⟩⟩
  rw [he]

end
end Conditioning.Pattern
