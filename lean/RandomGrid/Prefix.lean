import RandomGrid.InformationBudget

/-! Reversed prefixes of a finite alphabet. Zero-mass histories are
discarded before conditioning. Adjacent exchange gives the Step identity. -/
namespace RandomGrid.Tagged
open Finset Real
noncomputable section

variable {ι : Type*} [DecidableEq ι]

def words (s : Finset ι) : ℕ → Finset (List ι)
  | 0 => {[]}
  | n+1 => ((words s n) ×ˢ s).image fun a => a.2 :: a.1

theorem cons_word {s : Finset ι} {n : ℕ} {a : List ι} {x : ι}
    (ha : a ∈ words s n) (hx : x ∈ s) : x :: a ∈ words s (n+1) := by
  rw [words]
  exact mem_image.mpr ⟨(a,x),mem_product.mpr ⟨ha,hx⟩,rfl⟩

theorem word_sum (s : Finset ι) (n : ℕ) (f : List ι → ℝ) :
    (∑ a ∈ words s (n+1), f a) = ∑ a ∈ words s n, ∑ x ∈ s, f (x::a) := by
  rw [words,sum_image, sum_product]
  rintro ⟨a,x⟩ _ ⟨b,y⟩ _ hh
  simp only [List.cons.injEq] at hh
  exact Prod.ext hh.2 hh.1

structure PrefixLaw (s : Finset ι) (k : ℕ) where
  mass : List ι → ℝ
  root : mass [] = 1
  nn : ∀ a, 0 ≤ mass a
  children : ∀ i < k, ∀ a ∈ words s i, ∑ x ∈ s, mass (x :: a) = mass a
  swap : ∀ i, i+1 < k → ∀ a ∈ words s i, ∀ x ∈ s, ∀ y ∈ s,
    mass (y :: x :: a) = mass (x :: y :: a)

namespace PrefixLaw
variable {s : Finset ι} {k : ℕ} (L : PrefixLaw s k)

def nextProb (a : List ι) (x : ι) := L.mass (x :: a) / L.mass a
def history (i : ℕ) := (words s i).filter fun a => 0 < L.mass a

theorem normalized (i : ℕ) (hi : i ≤ k) : ∑ a ∈ words s i, L.mass a = 1 := by
  induction i with
  | zero => simp [words,L.root]
  | succ i ih =>
    rw [word_sum, ← ih (by omega)]
    exact sum_congr rfl (L.children i hi)

theorem zero_cons {i : ℕ} (hi : i < k) {a : List ι} (ha : a ∈ words s i) (hz : L.mass a = 0)
    {x : ι} (hx : x ∈ s) : L.mass (x :: a) = 0 := by
  have hh := single_le_sum (f := fun y => L.mass (y :: a)) (fun y _ => L.nn _) hx
  rw [L.children i hi a ha,hz] at hh
  exact le_antisymm hh (L.nn _)

theorem mass_next {i : ℕ} (hi : i < k) {a : List ι} (ha : a ∈ words s i)
    {x : ι} (hx : x ∈ s) : L.mass a * L.nextProb a x = L.mass (x :: a) := by
  by_cases hz : L.mass a = 0
  · rw [hz, zero_mul, L.zero_cons hi ha hz hx]
  exact mul_div_cancel₀ _ hz

theorem next_nn (a : List ι) (x : ι) : 0 ≤ L.nextProb a x :=
  div_nonneg (L.nn _) (L.nn _)

theorem next_total {i : ℕ} (hi : i < k) {a : List ι} (ha : a ∈ words s i)
    (hp : 0 < L.mass a) : ∑ x ∈ s, L.nextProb a x = 1 := by
  apply mul_left_cancel₀ hp.ne'
  rw [mul_sum,mul_one]
  exact (sum_congr rfl (fun _ hx => L.mass_next hi ha hx)).trans (L.children i hi a ha)

theorem step {i : ℕ} (hi : i+1 < k) {a : List ι} (ha : a ∈ words s i)
    (hp : 0 < L.mass a) : Step s (L.nextProb a) (fun x => L.nextProb (x::a)) := by
  have hi' : i < k := by omega
  refine ⟨fun x _ => L.next_nn a x,L.next_total hi' ha hp,
    fun x _ _ y _ => L.next_nn (x::a) y,?_,?_⟩
  · intro x hx hx'
    apply L.next_total hi (cons_word ha hx)
    exact (L.mass_next hi' ha hx) ▸ mul_pos hp hx'
  · intro y hy
    apply mul_left_cancel₀ hp.ne'
    rw [mul_sum, L.mass_next hi' ha hy]
    refine Eq.trans ?_ (L.children (i+1) hi (y::a) (cons_word ha hy))
    apply sum_congr rfl
    intro x hx
    rw [← mul_assoc, L.mass_next hi' ha hx,L.mass_next hi (cons_word ha hx) hy,
      L.swap i hi a ha x hx y hy]

theorem weighted_history (i : ℕ) (F : List ι → ℝ) :
    (∑ a ∈ L.history i, L.mass a * F a) = ∑ a ∈ words s i, L.mass a * F a := by
  rw [history,sum_filter]
  apply sum_congr rfl
  intro a _
  rcases (L.nn a).eq_or_lt with h|h
  · simp [← h]
  · simp [h]

theorem transport {i : ℕ} (hi : i < k) (F : (ι → ℝ) → ℝ) :
    (∑ a ∈ L.history (i+1), L.mass a * F (L.nextProb a)) =
      ∑ a ∈ L.history i, L.mass a * ∑ j ∈ s, L.nextProb a j * F (L.nextProb (j::a)) := by
  rw [L.weighted_history, L.weighted_history, word_sum]
  apply sum_congr rfl
  intro a ha
  rw [mul_sum]
  apply sum_congr rfl
  intro x hx
  rw [← mul_assoc,L.mass_next hi ha hx]

def reveal (L : PrefixLaw s (k+1)) : Reveal ι (List ι) s k where
  histories := L.history
  w := fun _ => L.mass
  p := fun _ => L.nextProb
  K := fun _ a x => L.nextProb (x :: a)
  nn := fun _ _ a _ => L.nn a
  total := by
    intro i hi
    simpa only [mul_one] using (L.weighted_history i (fun _ => 1)).trans
      (by simpa using L.normalized i (show i ≤ k+1 by omega) :
        (∑ a ∈ words s i, L.mass a * 1) = 1)
  pn := fun _ _ a _ x _ => L.next_nn a x
  pt := fun _ hi _ ha => L.next_total (Nat.lt_succ_of_le hi)
    (mem_filter.mp ha).1 (mem_filter.mp ha).2
  step := fun _ hi _ ha => L.step (Nat.succ_lt_succ hi)
    (mem_filter.mp ha).1 (mem_filter.mp ha).2
  transport := fun _ hi => L.transport (by omega)

end PrefixLaw
end
end RandomGrid.Tagged
