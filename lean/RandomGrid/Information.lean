import RandomGrid.BadPairs

/-! Information increments on a finite next-site probability tree.
The averaging condition is the martingale identity from exchangeability. -/
namespace RandomGrid.Tagged
open Real Finset
noncomputable section

def term (a u : ℝ) := a * log (a/u)

theorem term_step {a b u : ℝ} (hs : b = 0 → a = 0) (hu : u = 0 → b = 0) :
    term a u = term b u + D a b + (a-b)*(1+log (b/u)) := by
  by_cases hz : a = 0
  · simp only [term,D,hz,zero_mul]
    ring
  have hb : b ≠ 0 := fun h => hz (hs h)
  have ht : u ≠ 0 := fun h => hb (hu h)
  unfold term D
  rw [log_div hz ht,log_div hb ht,log_div hz hb]
  ring

variable {ι : Type*} {s : Finset ι} {p : ι → ℝ} {K : ι → ι → ℝ}

structure Step (s : Finset ι) (p : ι → ℝ) (K : ι → ι → ℝ) : Prop where
  nn : ∀ i ∈ s, 0 ≤ p i
  total : ∑ i ∈ s, p i = 1
  next_nn : ∀ i ∈ s, 0 < p i → ∀ j ∈ s, 0 ≤ K i j
  next_total : ∀ i ∈ s, 0 < p i → ∑ j ∈ s, K i j = 1
  mean : ∀ j ∈ s, ∑ i ∈ s, p i * K i j = p j

theorem Step.support (h : Step s p K) (i : ι) (hi : i ∈ s) (hp : 0 < p i)
    (j : ι) (hj : j ∈ s) (hz : p j = 0) : K i j = 0 := by
  have hh : ∀ a ∈ s, 0 ≤ p a * K a j := by
    intro a ha
    rcases (h.nn a ha).eq_or_lt with ht|ht
    · rw [← ht,zero_mul]
    · exact mul_nonneg ht.le (h.next_nn a ha ht j hj)
  have ht := single_le_sum hh hi
  rw [h.mean _ hj,hz] at ht
  exact (mul_eq_zero.mp (le_antisymm ht (hh _ hi))).resolve_left hp.ne'

theorem Step.component (h : Step s p K) (j : ι) (hj : j ∈ s)
    (u : ℝ) (hu : u = 0 → p j = 0) :
    (∑ i ∈ s, p i * term (K i j) u) =
      term (p j) u + ∑ i ∈ s, p i * D (K i j) (p j) := by
  calc
    _ = ∑ i ∈ s, (p i * term (p j) u + p i * D (K i j) (p j) +
        (p i*K i j - p i*p j)*(1+log (p j/u))) := by
      apply sum_congr rfl
      intro i hi
      rcases (h.nn i hi).eq_or_lt with hp|hp
      · simp [← hp]
      rw [term_step (h.support i hi hp j hj) hu]
      ring
    _ = _ := by
      rw [sum_add_distrib,sum_add_distrib,← sum_mul,← sum_mul,sum_sub_distrib,
        ← sum_mul,h.mean _ hj,h.total]
      ring

def info (s : Finset ι) (p c u : ι → ℝ) := ∑ j ∈ s, c j * term (p j) (u j)
def increment (s : Finset ι) (p c : ι → ℝ) (K : ι → ι → ℝ) :=
  ∑ i ∈ s, p i * ∑ j ∈ s, c j * D (K i j) (p j)

theorem Step.increment_eq (h : Step s p K) (c u : ι → ℝ)
    (hu : ∀ j ∈ s, u j = 0 → p j = 0) :
    (∑ i ∈ s, p i * info s (K i) c u) - info s p c u = increment s p c K := by
  unfold info increment
  simp only [mul_sum]
  rw [sum_comm, ← sum_sub_distrib]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  have hh := congrArg (fun v => c j * v) (h.component j hj (u j) (hu j hj))
  simp only [mul_add,mul_sum,mul_left_comm (c j)] at hh
  exact sub_eq_of_eq_add' hh

theorem Step.increment_nonneg (h : Step s p K) (c : ι → ℝ) (hc : ∀ j ∈ s, 0 ≤ c j) :
    0 ≤ increment s p c K := by
  apply sum_nonneg
  intro i hi
  rcases (h.nn i hi).eq_or_lt with hp|hp
  · rw [← hp,zero_mul]
  apply mul_nonneg hp.le
  apply sum_nonneg
  intro j hj
  exact mul_nonneg (hc j hj) (D_nonneg (h.next_nn i hi hp j hj) (h.nn j hj)
    (h.support i hi hp j hj))

theorem Step.kl_eq (h : Step s p K) :
    increment s p (fun _ => 1) K = ∑ i ∈ s, p i * KL s (K i) p := by
  unfold increment
  apply sum_congr rfl
  intro i hi
  rcases (h.nn i hi).eq_or_lt with hp|hp
  · simp [← hp]
  simp only [one_mul,sum_D s (K i) p (h.next_total i hi hp) h.total]

theorem Step.bad_cost (h : Step s p K) {η : ℝ} (he : 0 < η) (hu : η < 1)
    [∀ x, DecidablePred (bad p K η x)] :
    offCost η * (∑ x ∈ s, ∑ y ∈ s with bad p K η x y, p x * p y) ≤
      increment s p (fun _ => 1) K := by
  rw [h.kl_eq]
  exact bad_pair_bound s p K h.nn h.total h.next_nn h.next_total h.support he hu

end
end RandomGrid.Tagged
