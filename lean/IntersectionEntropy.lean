import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Finite reference measures for posterior intersections, Section 4.
In a history state u, mass u represents the probability of including
the current union. A state can record the full ordered prefix. -/

namespace IntersectionEntropy

noncomputable section
open Finset

variable {E S U : Type*} [Fintype E] [Fintype S] [DecidableEq S]

/-- cap is indexed by the possible intersections, not by histories.
The input inequality uses multiplication so that a zero-mass union
never requires conditioning on an impossible event. -/
theorem coded_row (g : E → S) (cap h : S → ℝ) (z inc next : E → ℝ) (m : ℝ)
    (hm : 0 ≤ m) (hz : ∀ i, 0 ≤ z i) (hi : ∀ i, 0 < inc i)
    (hc : ∀ i, 0 < cap (g i)) (hh : ∀ s, 0 ≤ h s) (hs : ∑ s, h s ≤ 1)
    (hsub : ∀ i, next i * cap (g i) ≤ m * inc i)
    (hpack : ∀ s ∈ univ.image g, ∑ i ∈ univ.filter (fun i => g i = s), z i ≤ cap s) :
    (∑ i, h (g i) * (z i / inc i) * next i) ≤ m := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := g)
    (fun i _ => mem_univ (g i))]
  refine le_trans (b := ∑ s, (h s * m)) (sum_le_sum fun s _ => ?_) ?_
  · by_cases hu : s ∈ univ.image g
    · have cs : 0 < cap s := by
        obtain ⟨i, _, rfl⟩ := mem_image.mp hu
        exact hc i
      calc
        _ ≤ ∑ i ∈ univ.filter (fun i => g i = s), z i * (h s * m / cap s) := by
          refine sum_le_sum fun i hi' => ?_
          have he := (mem_filter.mp hi').2
          have h1 := hsub i
          rw [he] at h1 ⊢
          have h2 : next i / inc i ≤ m / cap s :=
            (div_le_div_iff₀ (hi i) cs).mpr h1
          convert mul_le_mul_of_nonneg_left h2 (mul_nonneg (hh s) (hz i)) using 1 <;> ring
        _ ≤ cap s * (h s * m / cap s) := by
          rw [← sum_mul]
          exact mul_le_mul_of_nonneg_right (hpack s hu)
            (div_nonneg (mul_nonneg (hh s) hm) cs.le)
        _ = _ := by field_simp
    · have empty : univ.filter (fun i => g i = s) = ∅ := by
        ext i
        simp
        exact fun he => hu (mem_image.mpr ⟨i, mem_univ i, he⟩)
      rw [empty, sum_empty]
      exact mul_nonneg (hh s) hm
  · rw [← sum_mul]
    exact (mul_le_mul_of_nonneg_right hs hm).trans (one_mul m).le

/-- Total mass of all continuations of a history. At depth zero
we have integrated the sample over all supersets of its union. -/
def tree (step : U → E → U) (a : U → E → ℝ) (mass : U → ℝ) : ℕ → U → ℝ
  | 0, u => mass u
  | n+1, u => ∑ i, a u i * tree step a mass n (step u i)

theorem tree_bound (step : U → E → U) (a : U → E → ℝ) (mass : U → ℝ)
    (ha : ∀ u i, 0 ≤ a u i)
    (h : ∀ u, (∑ i, a u i * mass (step u i)) ≤ mass u)
    (n : ℕ) (u : U) : tree step a mass n u ≤ mass u := by
  induction n generalizing u with
  | zero => exact le_rfl
  | succ n ih =>
    rw [tree]
    exact (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (ih (step u i)) (ha u i)).trans (h u)

/-- Total reference mass in (4.4), with all samples integrated out.
start i is the state after the first draw. -/
theorem reference_mass (start : E → U) (step : U → E → U)
    (mass : U → ℝ) (g : U → E → S) (cap : S → ℝ) (h : U → S → ℝ)
    (t z inc : E → ℝ)
    (hm : ∀ u, 0 ≤ mass u) (hz : ∀ i, 0 ≤ z i) (hi : ∀ i, 0 < inc i)
    (ht : ∀ i, 0 ≤ t i) (hts : ∑ i, t i = 1)
    (hstart : ∀ i, mass (start i) = inc i)
    (hc : ∀ u i, 0 < cap (g u i)) (hh : ∀ u s, 0 ≤ h u s) (hs : ∀ u, ∑ s, h u s ≤ 1)
    (hsub : ∀ u i, mass (step u i) * cap (g u i) ≤ mass u * inc i)
    (hpack : ∀ u, ∀ s ∈ univ.image (g u),
      ∑ i ∈ univ.filter (fun i => g u i = s), z i ≤ cap s) (n : ℕ) :
    (∑ i, t i / inc i * tree step (fun u j => h u (g u j) * (z j / inc j))
      mass n (start i)) ≤ 1 := by
  refine le_trans (b := ∑ i, t i) (sum_le_sum fun i _ => ?_) hts.le
  have htree := tree_bound step (fun u j => h u (g u j) * (z j / inc j)) mass
    (fun u j => mul_nonneg (hh u _) (div_nonneg (hz j) (hi j).le))
    (fun u => coded_row (g u) cap (h u) z inc (fun j => mass (step u j))
      (mass u) (hm u) hz hi (hc u) (hh u) (hs u) (hsub u) (hpack u)) n (start i)
  rw [hstart] at htree
  exact (mul_le_mul_of_nonneg_left htree (div_nonneg (ht i) (hi i).le)).trans
    (div_mul_cancel₀ (t i) (hi i).ne').le

/-- Log-sum inequality with the reference allowed to have mass below one.
Only the support of p must be covered. -/
theorem reference_kl (p r : E → ℝ) (hp : ∀ i, 0 ≤ p i) (hr : ∀ i, 0 ≤ r i)
    (hp1 : ∑ i, p i = 1) (hr1 : ∑ i, r i ≤ 1)
    (hs : ∀ i, 0 < p i → 0 < r i) :
    0 ≤ ∑ i, p i * Real.log (p i / r i) := by
  calc
    0 ≤ ∑ i, (p i - r i) := by rw [sum_sub_distrib, hp1]; exact sub_nonneg.mpr hr1
    _ ≤ _ := by
      refine sum_le_sum fun i _ => ?_
      rcases (hp i).eq_or_lt with h|h
      · simp [← h, hr i]
      have hri := hs i h
      have hlog := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos hri h)) h.le
      rw [Real.log_div hri.ne' h.ne', mul_sub, mul_sub, mul_div_cancel₀ _ h.ne'] at hlog
      rw [Real.log_div h.ne' hri.ne']
      linarith only [hlog]

/-- On each sampled path, p is its actual mass and the reference
mass is the product of an uncoded mass w and the code probability b.
The log excess of the uncoded mass is paid for by the code length. -/
theorem code_cost (p w b : E → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hw : ∀ i, 0 ≤ w i) (hb : ∀ i, 0 ≤ b i)
    (hp1 : ∑ i, p i = 1) (hr1 : ∑ i, w i * b i ≤ 1)
    (hs : ∀ i, 0 < p i → 0 < w i ∧ 0 < b i) :
    (∑ i, p i * Real.log (w i / p i)) ≤ ∑ i, p i * (-Real.log (b i)) := by
  have h := reference_kl p (fun i => w i * b i) hp
    (fun i => mul_nonneg (hw i) (hb i)) hp1 hr1
    (fun i hi => mul_pos (hs i hi).1 (hs i hi).2)
  rw [← sub_nonneg, ← sum_sub_distrib]
  refine h.trans (le_of_eq (sum_congr rfl fun i _ => ?_))
  rcases (hp i).eq_or_lt with h0|hi
  · simp [← h0]
  obtain ⟨hw',hb'⟩ := hs i hi
  rw [Real.log_div hi.ne' (mul_pos hw' hb').ne', Real.log_mul hw'.ne' hb'.ne',
    Real.log_div hw'.ne' hi.ne']
  ring

/-- Interpolation at adjacent integer depths cancels the extra
conditional divergence in the variational upper bound. -/
theorem interpolate (D J C A B η : ℝ) (u : ℕ) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (h₀ : (u : ℝ) * (D-J) ≤ (u+1 : ℝ) * C + A)
    (h₁ : (u+1 : ℝ) * (D-J) ≤ (u+2 : ℝ) * C + (A+B)) :
    ((u : ℝ)+η)*(D-J) - ((u : ℝ)+η+1)*C ≤ A + η*B := by
  linarith only [mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hη'),
    mul_le_mul_of_nonneg_left h₁ hη]

section Pair

variable {Ω : Type*} [Fintype Ω]

/-- Conditional joint masses under planting. p is the null law, t the
prior, f the inclusion density, and d the posterior. The identity
d(w,j) * L(w,j) = z(j) * f(j,w) is required only when the first
draw has positive mass. At order one L is the count divided by the
second edge's score. -/
def pair (p : Ω → ℝ) (t : E → ℝ) (f : E → Ω → ℝ) (d : Ω → E → ℝ)
    (i j : E) (w : Ω) : ℝ := t i * (p w * f i w) * d w j

theorem pair_mass (p : Ω → ℝ) (t : E → ℝ) (f : E → Ω → ℝ) (d : Ω → E → ℝ)
    (ht : ∑ i, t i = 1) (hf : ∀ i, ∑ w, p w * f i w = 1)
    (hd : ∀ w, ∑ j, d w j = 1) :
    (∑ i, ∑ j, ∑ w, pair p t f d i j w) = 1 := by
  refine Eq.trans ?_ ht
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [pair, ← mul_sum, hd, mul_one, hf]

theorem pair_reference (p : Ω → ℝ) (t z : E → ℝ) (f : E → Ω → ℝ)
    (d L : Ω → E → ℝ) (g : E → E → S) (cap : S → ℝ) (h : E → S → ℝ)
    (ht : ∀ i, 0 ≤ t i) (hts : ∑ i, t i = 1) (hz : ∀ j, 0 ≤ z j)
    (hc : ∀ i j, 0 < cap (g i j)) (hh : ∀ i s, 0 ≤ h i s) (hs : ∀ i, ∑ s, h i s ≤ 1)
    (hk : ∀ i j, (∑ w, p w * f i w * f j w) * cap (g i j) ≤ 1)
    (hpack : ∀ i, ∀ s ∈ univ.image (g i),
      ∑ j ∈ univ.filter (fun j => g i j = s), z j ≤ cap s)
    (hr : ∀ i j w, t i * (p w * f i w) ≠ 0 → d w j * L w j = z j * f j w) :
    (∑ i, ∑ j, ∑ w, pair p t f d i j w * L w j * h i (g i j)) ≤ 1 := by
  refine le_trans (b := ∑ i, t i) (sum_le_sum fun i _ => ?_) hts.le
  have hrow := coded_row (g i) cap (h i) z (fun _ => 1)
    (fun j => ∑ w, p w * f i w * f j w) 1 zero_le_one hz
    (fun _ => zero_lt_one) (hc i) (hh i) (hs i) (by simpa using hk i) (hpack i)
  refine le_trans (le_of_eq ?_)
    ((mul_le_mul_of_nonneg_left hrow (ht i)).trans (mul_one _).le)
  simp only [mul_sum, div_one, pair]
  refine sum_congr rfl fun j _ => sum_congr rfl fun w _ => ?_
  by_cases ha : t i * (p w * f i w) = 0
  · rw [ha, zero_mul, zero_mul, zero_mul]
    have hz0 := congrArg (fun x => x * z j * f j w * h i (g i j)) ha
    dsimp at hz0
    linarith only [hz0]
  · rw [mul_assoc (t i * _) (d w j), hr i j w ha]
    ring

/-- Conditional entropy bound for the order-one score, given the
reference mass estimate above. h can be any code covering the support. -/
theorem pair_entropy (a : E → E → Ω → ℝ) (L : Ω → E → ℝ) (b : E → E → ℝ)
    (ha : ∀ i j w, 0 ≤ a i j w) (hl : ∀ w j, 0 ≤ L w j) (hb : ∀ i j, 0 ≤ b i j)
    (hs : ∀ i j w, 0 < a i j w → 0 < L w j ∧ 0 < b i j)
    (ha1 : (∑ i, ∑ j, ∑ w, a i j w) = 1)
    (hm : (∑ i, ∑ j, ∑ w, a i j w * L w j * b i j) ≤ 1) :
    (∑ i, ∑ j, ∑ w, a i j w * Real.log (L w j)) ≤
      ∑ i, ∑ j, ∑ w, a i j w * (-Real.log (b i j)) := by
  have he := code_cost (fun v : E × E × Ω => a v.1 v.2.1 v.2.2)
    (fun v => a v.1 v.2.1 v.2.2 * L v.2.2 v.2.1) (fun v => b v.1 v.2.1)
    (fun _ => ha _ _ _) (fun _ => mul_nonneg (ha _ _ _) (hl _ _))
    (fun _ => hb _ _) (by simpa only [Fintype.sum_prod_type] using ha1)
    (by simpa only [Fintype.sum_prod_type] using hm)
    (fun v hv => ⟨mul_pos hv (hs _ _ _ hv).1, (hs _ _ _ hv).2⟩)
  simp only [Fintype.sum_prod_type] at he
  refine le_trans (le_of_eq ?_) he
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun w _ => ?_
  rcases (ha i j w).eq_or_lt with h0|h0
  · simp [← h0]
  rw [mul_div_cancel_left₀ _ h0.ne']

end Pair

end
end IntersectionEntropy
