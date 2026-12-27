import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Weighted hypergraph counts: finite comparisons in Sections 2, 3 and 5.
For an edge i and outcome w, f i w is its inclusion indicator divided by
its inclusion probability. The results work for nonnegative kernels as well.
Joint planted masses are p w * (a i * f i w), before normalization. -/

namespace WitnessPacking
open Finset
noncomputable section
variable {E Ω S : Type*} [Fintype E] [Fintype Ω]

def count (a : E → ℝ) (f : E → Ω → ℝ) (w : Ω) : ℝ :=
  ∑ i, a i * f i w

/-- Group the row of pair intensities by the intersection with the fixed edge.
Each group consumes at most one unit. -/
theorem row_bound [DecidableEq S] (g : E → S) (cap : S → ℝ)
    (z k : E → ℝ) (hz : ∀ j, 0 ≤ z j) (hc : ∀ j, 0 < cap (g j))
    (hk : ∀ j, k j ≤ 1 / cap (g j))
    (hpack : ∀ s ∈ univ.image g, (∑ j ∈ univ.filter (fun j => g j = s), z j) ≤ cap s) :
    (∑ j, z j * k j) ≤ ((univ.image g).card : ℝ) := by
  calc
    _ = ∑ s ∈ univ.image g, ∑ j ∈ univ.filter (fun j => g j = s), z j * k j := by
      rw [sum_fiberwise_of_maps_to (fun j _ => mem_image_of_mem g (mem_univ j))]
    _ ≤ ∑ _s ∈ univ.image g, (1:ℝ) := by
      refine sum_le_sum fun s hs => ?_
      have cp : 0 < cap s := by
        obtain ⟨j, _, rfl⟩ := mem_image.mp hs
        exact hc j
      calc
        _ ≤ ∑ j ∈ univ.filter (fun j => g j = s), z j * (1/cap s) := by
          refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (hz j)
          rw [← (mem_filter.mp hj).2]
          exact hk j
        _ ≤ 1 := by
          rw [← sum_mul, ← div_eq_mul_one_div]
          exact (div_le_one cp).mpr (hpack s hs)
    _ = _ := by simp

theorem conditional_bound [DecidableEq S] (p : Ω → ℝ) (f : E → Ω → ℝ)
    (i : E) (g : E → S) (cap : S → ℝ) (z : E → ℝ)
    (hz : ∀ j, 0 ≤ z j) (hc : ∀ j, 0 < cap (g j))
    (hk : ∀ j, (∑ w, p w * f i w * f j w) ≤ 1 / cap (g j))
    (hpack : ∀ s ∈ univ.image g, (∑ j ∈ univ.filter (fun j => g j = s), z j) ≤ cap s) :
    (∑ w, p w * f i w * count z f w) ≤ ((univ.image g).card : ℝ) := by
  refine le_trans (le_of_eq ?_) (row_bound g cap z _ hz hc hk hpack)
  simp only [count, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun w _ => by ring

/-- The first planted ratio bound, with any given score D.
For the common packing the row hypothesis follows from conditional_bound. -/
theorem forward_ratio (p : Ω → ℝ) (a D : E → ℝ) (f : E → Ω → ℝ) (B : ℝ)
    (ha : ∀ i, 0 ≤ a i)
    (hrow : ∀ i, (∑ w, p w * f i w * count (fun j => a j / D j) f w) ≤ B) :
    (∑ w, ∑ i, p w * (a i * f i w) * (count a f w / D i)) ≤ B * ∑ i, a i := by
  calc
    _ = ∑ i, a i * ∑ w, p w * f i w * count (fun j => a j / D j) f w := by
      simp only [mul_sum]
      rw [sum_comm (s := univ) (t := univ) (f := fun i w =>
        a i * (p w * f i w * count (fun j => a j / D j) f w))]
      refine sum_congr rfl fun w _ => ?_
      simp only [count, mul_sum, sum_mul, div_eq_mul_inv]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      ring
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [mul_comm B]
      exact mul_le_mul_of_nonneg_left (hrow i) (ha i)

/-- The reverse ratio uses only a dominating cost V on outcomes.
It has no assumptions concerning correlations between the edges. -/
theorem reverse_ratio (p : Ω → ℝ) (a D : E → ℝ) (f : E → Ω → ℝ) (V : Ω → ℝ)
    (hp : ∀ w, 0 ≤ p w) (ha : ∀ i, 0 ≤ a i) (hf : ∀ i w, 0 ≤ f i w)
    (hv : ∀ w, 0 ≤ V w) (hdom : ∀ i w, 0 < f i w → D i ≤ V w) :
    (∑ w, ∑ i, p w * (a i * f i w) * (D i / count a f w)) ≤ ∑ w, p w * V w := by
  refine sum_le_sum fun w _ => ?_
  have hc : 0 ≤ count a f w := sum_nonneg fun i _ => mul_nonneg (ha i) (hf i w)
  rcases hc.eq_or_lt with h|h
  · simp only [← h, div_zero, mul_zero, sum_const_zero]
    exact mul_nonneg (hp w) (hv w)
  calc
    _ ≤ ∑ i, p w * (a i * f i w) * (V w / count a f w) := by
      refine sum_le_sum fun i _ => ?_
      rcases (hf i w).eq_or_lt with he|he
      · simp [← he]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hdom i w he) hc)
        (mul_nonneg (hp w) (mul_nonneg (ha i) (hf i w)))
    _ = _ := by
      rw [← sum_mul, ← mul_sum]
      change p w * count a f w * (V w / count a f w) = _
      field_simp [h.ne']
      ring

omit [Fintype E] [Fintype Ω] in
/-- A nonnegative price on subset events dominates the sum of the prices of
all subevents guaranteed by the edge. -/
theorem price_dominates [Fintype S] (covered : E → S → Prop)
    [∀ i, DecidablePred (covered i)] (event : Ω → S → Prop)
    [∀ w, DecidablePred (event w)] (y : S → ℝ) (hy : ∀ s, 0 ≤ y s)
    (i : E) (w : Ω) (h : ∀ s, covered i s → event w s) :
    (∑ s, if covered i s then y s else 0) ≤ ∑ s, if event w s then y s else 0 := by
  refine sum_le_sum fun s _ => ?_
  by_cases hs : covered i s
  · simp [hs, h s hs]
  simp only [if_neg hs]
  split <;> simp [hy s]

/-- Complementary slackness identifies expected total price with the mean.
Tightness is needed only at positive prices. -/
theorem price_mean [Fintype S] (covered : E → S → Prop)
    [∀ i, DecidablePred (covered i)] (y cap : S → ℝ) (a z : E → ℝ)
    (hy : ∀ s, 0 ≤ y s)
    (hcost : ∀ i, z i * (∑ s, if covered i s then y s else 0) = a i)
    (htight : ∀ s, 0 < y s → (∑ i, if covered i s then z i else 0) = cap s) :
    (∑ s, y s * cap s) = ∑ i, a i := by
  calc
    _ = ∑ s, y s * ∑ i, if covered i s then z i else 0 := by
      refine sum_congr rfl fun s _ => ?_
      rcases (hy s).eq_or_lt with h|h
      · rw [← h, zero_mul, zero_mul]
      rw [htight s h]
    _ = _ := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← hcost i, mul_sum]
      refine sum_congr rfl fun s _ => ?_
      split <;> ring

/-- Fully assembled reverse comparison. The price of each realized event
is charged once, even if many edges ask for the same event. -/
theorem reverse_from_prices [Fintype S] (covered : E → S → Prop)
    [∀ i, DecidablePred (covered i)] (event : Ω → S → Prop)
    [∀ w, DecidablePred (event w)] (p : Ω → ℝ) (a z D : E → ℝ)
    (f : E → Ω → ℝ) (y : S → ℝ)
    (hp : ∀ w, 0 ≤ p w) (ha : ∀ i, 0 ≤ a i) (hf : ∀ i w, 0 ≤ f i w)
    (hy : ∀ s, 0 ≤ y s) (hscore : ∀ i, D i = ∑ s, if covered i s then y s else 0)
    (hcost : ∀ i, z i * D i = a i)
    (hcov : ∀ i w, 0 < f i w → ∀ s, covered i s → event w s)
    (htight : ∀ s, 0 < y s → (∑ i, if covered i s then z i else 0) =
        ∑ w, if event w s then p w else 0) :
    (∑ w, ∑ i, p w * (a i * f i w) * (D i / count a f w)) ≤ ∑ i, a i := by
  let V := fun w => ∑ s, if event w s then y s else 0
  have hv (w) : 0 ≤ V w := by
    apply sum_nonneg
    intro s _
    split <;> simp [hy s]
  have hdom (i w) (h : 0 < f i w) : D i ≤ V w := by
    rw [hscore i]
    exact price_dominates covered event y hy i w (hcov i w h)
  refine (reverse_ratio p a D f V hp ha hf hv hdom).trans_eq ?_
  have hcost' (i) : z i * (∑ s, if covered i s then y s else 0) = a i := by
    rw [← hscore, hcost]
  rw [← price_mean covered y _ a z hy hcost' htight]
  simp only [V, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => sum_congr rfl fun w _ => ?_
  split <;> ring

/-- Indicator kernels of events of masses b,c. The only input beyond positivity
is the four-term inequality for joint inclusion. -/
theorem kernel_pair (p : Ω → ℝ) (A B : Ω → Prop)
    [DecidablePred A] [DecidablePred B]
    {b c t : ℝ} (hb : 0 < b) (hc : 0 < c) (ht : 0 < t)
    (h : (∑ w, if A w ∧ B w then p w else 0) * t ≤ b*c) :
    (∑ w, p w * (if A w then 1/b else 0) * (if B w then 1/c else 0)) ≤ 1/t := by
  calc
    _ = (∑ w, if A w ∧ B w then p w else 0) / (b*c) := by
      simp only [div_eq_mul_inv, sum_mul]
      refine sum_congr rfl fun w _ => ?_
      by_cases a : A w <;> by_cases d : B w <;> simp [a, d]
      ring
    _ ≤ _ := (div_le_div_iff₀ (mul_pos hb hc) ht).mpr (by simpa using h)

/-- The two unnormalized inequalities (1.8) from incidence data. Neither a
numerical solution nor a limiting argument is assumed. The conditions on
prices and packing are exactly the finite optimality certificate. -/
theorem planted_comparison [Fintype S] [DecidableEq S]
    (covered : E → S → Prop) [∀ i, DecidablePred (covered i)]
    (event : Ω → S → Prop) [∀ w, DecidablePred (event w)]
    (present : E → Ω → Prop) [∀ i, DecidablePred (present i)]
    (g : E → E → S) (p : Ω → ℝ) (a D : E → ℝ) (y : S → ℝ) (B : ℝ)
    (hp : ∀ w, 0 ≤ p w) (ha : ∀ i, 0 ≤ a i) (hd : ∀ i, 0 < D i)
    (hy : ∀ s, 0 ≤ y s)
    (hscore : ∀ i, D i = ∑ s, if covered i s then y s else 0)
    (hcov : ∀ i w, present i w → ∀ s, covered i s → event w s)
    (hmeet : ∀ i j, covered j (g i j))
    (hB : ∀ i, ((univ.image (g i)).card : ℝ) ≤ B)
    (hm : ∀ i, 0 < ∑ w, if present i w then p w else 0)
    (hc : ∀ s, 0 < ∑ w, if event w s then p w else 0)
    (hsub : ∀ i j, (∑ w, if present i w ∧ present j w then p w else 0) *
        (∑ w, if event w (g i j) then p w else 0) ≤
        (∑ w, if present i w then p w else 0) * (∑ w, if present j w then p w else 0))
    (hpack : ∀ s, (∑ i, if covered i s then a i / D i else 0) ≤
        ∑ w, if event w s then p w else 0)
    (htight : ∀ s, 0 < y s → (∑ i, if covered i s then a i / D i else 0) =
        ∑ w, if event w s then p w else 0) :
    let f := fun i w => if present i w then 1 / (∑ v, if present i v then p v else 0) else 0
    (∑ w, ∑ i, p w * (a i * f i w) * (count a f w / D i)) ≤ B * ∑ i, a i ∧
    (∑ w, ∑ i, p w * (a i * f i w) * (D i / count a f w)) ≤ ∑ i, a i := by
  intro f
  let cap := fun s => ∑ w, if event w s then p w else 0
  have hz (i) : 0 ≤ a i / D i := div_nonneg (ha i) (hd i).le
  constructor
  · apply forward_ratio p a D f B ha
    intro i
    refine le_trans (conditional_bound p f i (g i) cap _ hz (fun j => hc (g i j)) ?_ ?_) (hB i)
    · intro j
      exact kernel_pair p (present i) (present j) (hm i) (hm j) (hc (g i j)) (hsub i j)
    · intro s _
      refine le_trans ?_ (hpack s)
      rw [sum_filter]
      refine sum_le_sum fun j _ => ?_
      by_cases e : g i j = s
      · subst s
        simp [hmeet]
      simp only [if_neg e]
      split
      · exact hz j
      · exact le_rfl
  · refine reverse_from_prices covered event p a (fun i => a i/D i) D f y hp ha ?_ hy
      hscore (fun i => div_mul_cancel₀ _ (hd i).ne') ?_ htight
    · intro i w
      unfold f
      split
      · exact div_nonneg zero_le_one (hm i).le
      · exact le_rfl
    · intro i w h
      apply hcov i w
      by_contra h'
      simp [f, h'] at h

end
end WitnessPacking
