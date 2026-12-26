import IndependentField

/-! Independence of tests on disjoint regions with inhomogeneous marginals. -/
namespace Conditioning.Pattern
open Finset Factorial Filter Topology
noncomputable section
variable {α : Type*} [DecidableEq α] {S : Finset α} {x : α}
  {g : Finset α → ℝ} {B : ℝ}


def localAvg (q : α → ℝ) (V : Finset α) (g : Finset α → ℝ) :=
  ∑ S ∈ V.powerset, weight q S * weight (fun x => 1-q x) (V \ S) * g S

def stable (g : Finset α → ℝ) (x : α) := ∀ S, g (insert x S) = g S

theorem avg_step (q : α → ℝ) (hx : x ∉ S) (g : Finset α → ℝ) :
    localAvg q (insert x S) g = (1-q x)*localAvg q S g +
      q x*localAvg q S (fun T => g (insert x T)) := by
  unfold localAvg weight
  rw [sum_powerset_insert hx,mul_sum,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro T ht
    have hn : x ∉ T := fun h => hx (mem_powerset.mp ht h)
    have he : insert x S \ T = insert x (S \ T) := by
      ext y
      by_cases h : y = x <;> simp [h,hn]
    rw [he,prod_insert (by simp [hx])]
    ring
  · apply sum_congr rfl
    intro T ht
    have hn : x ∉ T := fun h => hx (mem_powerset.mp ht h)
    have he : insert x S \ insert x T = S \ T := by
      ext y
      by_cases h : y = x <;> simp [h,hx]
    rw [he,prod_insert hn]
    ring

theorem field_factor (q : α → ℝ) (V : Finset α) (f g : Finset α → ℝ)
    (h : ∀ x, stable f x ∨ stable g x) :
    localAvg q V (fun S => f S * g S) = localAvg q V f * localAvg q V g := by
  induction V using Finset.induction_on generalizing f g with
  | empty => simp [localAvg,weight]
  | @insert x V hx ih =>
    have hs (a : Finset α → ℝ) (y : α) (ha : stable a y) :
        stable (fun S => a (insert x S)) y := by
      intro T
      change a (insert x (insert y T)) = a (insert x T)
      rw [insert_comm,ha _]
    rw [avg_step q hx,avg_step q hx,avg_step q hx,ih f g h,
      ih (fun S => f (insert x S)) (fun S => g (insert x S))
        (fun y => (h y).imp (hs f y) (hs g y))]
    rcases h x with hf|hg
    · simp_rw [show (fun T => f (insert x T)) = f from funext hf]; ring
    · simp_rw [show (fun T => g (insert x T)) = g from funext hg]; ring

def hits (R : Finset α) (k : ℕ) (S : Finset α) : ℝ := if (R ∩ S).card = k then 1 else 0

theorem hits_stable (hx : x ∉ S) (k : ℕ) : stable (hits S k) x := by
  intro T
  have he : S ∩ insert x T = S ∩ T := by
    ext y
    by_cases h : y = x <;> simp [h,hx]
  rw [hits,hits,he]

variable [Fintype α] {ι : Type*} [DecidableEq ι]

theorem independent_counts (q : α → ℝ) (R : ι → Finset α) (k : ι → ℕ)
    (h : Pairwise fun i j => Disjoint (R i) (R j)) (L : Finset ι) :
    evaluate (fieldWeight q) id (fun S => ∏ i ∈ L, hits (R i) (k i) S) =
      ∏ i ∈ L, evaluate (fieldWeight q) id (hits (R i) (k i)) := by
  induction L using Finset.induction_on with
  | empty => simpa only [prod_empty,evaluate,mul_one] using field_total q
  | @insert i L hi ih =>
    simp only [prod_insert hi]
    rw [← ih]
    apply field_factor q univ (hits (R i) (k i)) (fun S => ∏ j ∈ L, hits (R j) (k j) S)
    intro x
    by_cases hx : x ∈ R i
    · right
      intro S
      apply prod_congr rfl
      intro j hj
      have hn : i ≠ j := by rintro rfl; contradiction
      exact hits_stable (fun hy => disjoint_left.mp (h hn) hx hy) (k j) S
    · exact Or.inl (hits_stable hx _)

end
end Conditioning.Pattern
