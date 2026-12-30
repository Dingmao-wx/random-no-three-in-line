import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Connected support of cumulant coefficients and hypertree exponents. -/
noncomputable section
namespace Hypertree
open Finset
variable {I : Type*} [DecidableEq I]

/-- The root is implicit. m is the moment without the root, a with it.
The sum conditions on the set of other slots in the root's cell. -/
def Rooted (m a k : Finset I → ℝ) : Prop :=
  ∀ S, a S = ∑ U ∈ S.powerset, k U * m (S \ U)

/-- A family of moments split by a cut. The root belongs to the L side. -/
def Splits (m a : Finset I → ℝ) (L : Finset I) : Prop :=
  (∀ S, m S = m (S ∩ L) * m (S \ L)) ∧
  (∀ S, a S = a (S ∩ L) * m (S \ L))

theorem rooted_unique {m a k h : Finset I → ℝ} (hm : m ∅ = 1)
    (hk : Rooted m a k) (hh : Rooted m a h) (S : Finset I) : k S = h S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have he : (∑ U ∈ S.powerset, (k U * m (S \ U) - h U * m (S \ U))) = 0 := by
      rw [sum_sub_distrib, ← hk S, ← hh S, sub_self]
    rw [sum_eq_single_of_mem S (mem_powerset.mpr Subset.rfl) ?_, sdiff_self, Finset.bot_eq_empty, hm,
      mul_one, mul_one] at he
    · exact sub_eq_zero.mp he
    · intro U hU hu
      rw [ih U (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hU, hu⟩), sub_self]

theorem restricted_root {m a k : Finset I → ℝ} {L : Finset I}
    (hk : Rooted m a k) (hc : Splits m a L) :
    Rooted m a (fun U => if U ⊆ L then k U else 0) := by
  intro S
  rw [hc.2 S, hk (S ∩ L), sum_mul]
  let f := fun U : Finset I => (if U ⊆ L then k U else 0) * m (S \ U)
  have he : ∑ U ∈ (S ∩ L).powerset, f U = ∑ U ∈ S.powerset, f U := by
    apply sum_subset (powerset_mono.mpr inter_subset_left)
    intro U hU hn
    have h : ¬ U ⊆ L := fun e => hn (mem_powerset.mpr (subset_inter (mem_powerset.mp hU) e))
    simp [f, h]
  refine Eq.trans ?_ he
  apply sum_congr rfl
  intro U hu
  have h : U ⊆ L := (mem_powerset.mp hu).trans inter_subset_right
  have hi : (S \ U) ∩ L = (S ∩ L) \ U := by
    ext i
    simp only [mem_inter, mem_sdiff]
    exact ⟨fun e => ⟨⟨e.1.1, e.2⟩, e.1.2⟩, fun e => ⟨⟨e.1.1, e.2⟩, e.1.2⟩⟩
  have hd : (S \ U) \ L = S \ L := by
    ext i
    simp only [mem_sdiff]
    exact ⟨fun e => ⟨e.1.1, e.2⟩, fun e => ⟨⟨e.1, fun b => e.2 (h b)⟩, e.2⟩⟩
  change _ = (if U ⊆ L then k U else 0) * m (S \ U)
  rw [if_pos h, hc.1 (S \ U), hi, hd, mul_assoc]

theorem cut_cancellation {m a k : Finset I → ℝ} {L S : Finset I}
    (hm : m ∅ = 1) (hk : Rooted m a k) (hc : Splits m a L) (hs : ¬ S ⊆ L) :
    k S = 0 := by
  have h := rooted_unique hm hk (restricted_root hk hc) S
  rwa [if_neg hs] at h

variable {E : Type*}

/-- If all subfamily evaluations vanish, so does the squarefree coefficient. -/
theorem coefficient_zero (c : Finset E → ℝ) (A : Finset E)
    (h : ∀ B ⊆ A, ∑ U ∈ B.powerset, c U = 0) : c A = 0 := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    have he := h A Subset.rfl
    rw [sum_eq_single_of_mem A (mem_powerset.mpr Subset.rfl) ?_] at he
    · exact he
    · intro U hu hne
      have hU := mem_powerset.mp hu
      exact ih U (Finset.ssubset_iff_subset_ne.mpr ⟨hU, hne⟩)
        (fun B hb => h B (hb.trans hU))

/-- The coefficient supported on A cancels if enabling any subfamily of A
leaves a fixed cut across which moments factor. No nonzero ratios are assumed. -/
theorem disconnected_support (A : Finset E) (c : Finset E → ℝ)
    (S L : Finset I) (hs : ¬ S ⊆ L)
    (m a k : Finset E → Finset I → ℝ)
    (hm : ∀ B ⊆ A, m B ∅ = 1)
    (hk : ∀ B ⊆ A, Rooted (m B) (a B) (k B))
    (hc : ∀ B ⊆ A, Splits (m B) (a B) L)
    (he : ∀ B ⊆ A, k B S = ∑ U ∈ B.powerset, c U) : c A = 0 := by
  apply coefficient_zero
  intro B hb
  rw [← he B hb]
  exact cut_cancellation (hm B hb) (hk B hb) (hc B hb) hs

/-- Exponent paid for t new labels in rank q+1. -/
def cost (q t : ℕ) := t - t / q

theorem cost_bound (q t : ℕ) : (q-1)*t ≤ q*cost q t := by
  unfold cost
  rw [Nat.mul_sub, Nat.sub_mul, one_mul]
  have h := Nat.div_mul_le_self t q
  rw [Nat.mul_comm (t / q)] at h
  omega

/-- A positive transfer order can discount at most 2a-1 fresh labels. -/
theorem strict_transfer (q a t : ℕ) (hq : 2 ≤ q) (ha : 0 < a) :
    (q-1)*t < q*(a*(q-1)+cost q (t-(2*a-1))) := by
  have h : t < q*a + (t-(2*a-1)) := by
    have := Nat.mul_le_mul_right a hq
    omega
  calc
    _ < (q-1)*(q*a+(t-(2*a-1))) := Nat.mul_lt_mul_of_pos_left h (by omega)
    _ = q * (a*(q-1)) + (q-1)*(t-(2*a-1)) := by ring
    _ ≤ _ := by
      rw [Nat.mul_add q (a*(q-1))]
      exact Nat.add_le_add_left (cost_bound q _) _

theorem whole_step (q j u : ℕ) (h : (q-1)*(q*j) < q*u) :
    j*(q-1)+1 ≤ u := by
  have e : q*(j*(q-1)) < q*u := by
    rw [← show (q-1)*(q*j) = q*(j*(q-1)) by ring]
    exact h
  exact Nat.lt_of_mul_lt_mul_left e

theorem tree_sign (q j : ℕ) :
    (-1 : ℝ)^j * (-1)^(q*j+1) = (-1)^((q+1)*j+1) := by
  rw [← pow_add]
  congr 1
  ring

omit [DecidableEq I] in
/-- One strictly charged step saves a full integer power in the total. -/
theorem strict_exploration (S : Finset I) (q j : ℕ) (t u : I → ℕ)
    (ht : ∑ i ∈ S, t i = q*j)
    (hc : ∀ i ∈ S, (q-1)*t i ≤ q*u i)
    (hs : ∃ i ∈ S, (q-1)*t i < q*u i) :
    j*(q-1)+1 ≤ ∑ i ∈ S, u i := by
  apply whole_step q j
  rw [← ht, mul_sum, mul_sum]
  exact sum_lt_sum hc hs

/-- Entry (h,i) is the h-th forward difference of the normalized
falling-factorial moments at i. Only entries up to order N are used. -/
def diff (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, i => f i
  | h+1, i => diff f h (i+1) - diff f h i

/-- Transport the first-order recurrence through finite differences. -/
theorem transport_diff {N : ℕ} {m p : ℝ} {f : ℕ → ℝ}
    (hf : ∀ i : ℕ, i < N → (m-i*p)*f (i+1) = (m-i)*f i)
    (h i : ℕ) (hi : i+h < N) :
    (m-(i+(h : ℝ))*p)*diff f (h+1) i =
      -(i*(1-p)+h*(1-2*p))*diff f h i - h*(1-p)*diff f (h-1) i := by
  induction h generalizing i with
  | zero =>
    simp only [diff, Nat.cast_zero]
    linear_combination hf i (by omega)
  | succ h ih =>
    have a := ih (i+1) (by omega)
    have b := ih i (by omega)
    have c : (h : ℝ) * diff f h i =
        h * (diff f (h-1) (i+1) - diff f (h-1) i) := by
      cases h with
      | zero => simp
      | succ n => rw [Nat.succ_sub_one, diff]
    rw [Nat.succ_sub_one, diff]
    push_cast at a ⊢
    rw [diff] at a
    rw [diff] at b
    rw [diff, diff]
    linear_combination a - b + (1-p)*c

theorem centered_recurrence {N : ℕ} {m p : ℝ} {f : ℕ → ℝ}
    (hf : ∀ i : ℕ, i < N → (m-i*p)*f (i+1) = (m-i)*f i)
    (h : ℕ) (hh : h < N) :
    (m-h*p)*diff f (h+1) 0 =
      -h*((1-p)*diff f (h-1) 0 + (1-2*p)*diff f h 0) := by
  have e := transport_diff hf h 0 (by omega)
  simp only [Nat.cast_zero, zero_add, zero_mul] at e
  linear_combination e

end Hypertree
