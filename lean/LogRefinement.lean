import EntropyExchange
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Section 17: exact information cost of revealing a label.
The coordinate variables are absence probabilities conditional on the label.
All finite sums are conditional on the observation. -/

namespace LogRefinement
open Finset Real Set EntropyExchange
noncomputable section

def remainder (z a : ℝ) := z*(log z-log a)-z+a-(z-a)^2/2

theorem deriv_remainder (z a : ℝ) (ha : 0 < a) :
    HasDerivAt (remainder z) ((a-z)*(1-a)/a) a := by
  have hid : HasDerivAt (fun t : ℝ => t) 1 a := hasDerivAt_id a
  have h := (((((hasDerivAt_log ha.ne').const_sub (log z)).const_mul z).sub_const z).add
    hid).sub (((hid.const_sub z).pow 2).div_const 2)
  convert h using 1
  field_simp
  ring

theorem minimum (z a : ℝ) (hz : 0 < z) (ha : 0 < a) (hz' : z ≤ 1) (ha' : a ≤ 1) :
    remainder z z ≤ remainder z a := by
  have aux (x y : ℝ) (hx : 0 < x) (hxy : x < y) :
      ∃ t ∈ Ioo x y, (t-z)*(1-t)/t = (remainder z y - remainder z x)/(y-x) := by
    apply exists_hasDerivAt_eq_slope (remainder z) (fun t => (t-z)*(1-t)/t) hxy
    · exact fun t ht => (deriv_remainder z t (hx.trans_le ht.1)).continuousAt.continuousWithinAt
    · exact fun t ht => deriv_remainder z t (hx.trans ht.1)
  rcases lt_trichotomy z a with h|h|h
  · obtain ⟨t,ht,e⟩ := aux z a hz h
    rw [eq_div_iff (sub_pos.mpr h).ne'] at e
    exact sub_nonneg.mp (e ▸ mul_nonneg (div_nonneg
      (mul_nonneg (sub_nonneg.mpr ht.1.le) (sub_nonneg.mpr (ht.2.le.trans ha')))
      (hz.trans ht.1).le) (sub_nonneg.mpr h.le))
  · rw [h]
  · obtain ⟨t,ht,e⟩ := aux a z ha h
    rw [eq_div_iff (sub_pos.mpr h).ne'] at e
    exact sub_nonpos.mp (e ▸ mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.2.le)
        (sub_nonneg.mpr (ht.2.le.trans hz'))) (ha.trans ht.1).le) (sub_nonneg.mpr h.le))

theorem quadratic (z a : ℝ) (hz : 0 ≤ z) (ha : 0 ≤ a)
    (hz' : z ≤ 1) (ha' : a ≤ 1) (hs : a = 0 → z = 0) :
    (z-a)^2 ≤ 2*(z*(log z-log a)-z+a) := by
  by_cases h : z = 0
  · rw [h]
    nlinarith [mul_nonneg ha (sub_nonneg.mpr ha')]
  have t := minimum z a (lt_of_le_of_ne hz (Ne.symm h))
    (lt_of_le_of_ne ha (Ne.symm (mt hs h))) hz' ha'
  unfold remainder at t
  linarith only [t]

variable {β ι : Type*} [Fintype β] [Fintype ι]

/-- Positive label mass cannot give positive absence at a forced site. -/
theorem zero_support (w r : β → ℝ) (hw : ∀ b, 0 ≤ w b) (hr : ∀ b, 0 ≤ r b)
    (b : β) (hb : w b ≠ 0) (h : ∑ c, w c * r c = 0) : r b = 0 := by
  have t := (sum_eq_zero_iff_of_nonneg (fun c _ => mul_nonneg (hw c) (hr c))).mp h
  exact (mul_eq_zero.mp (t b (mem_univ b))).resolve_left hb

theorem centre (w r : β → ℝ) (a : ℝ) (hw : ∑ b, w b = 1)
    (ha : ∑ b, w b * r b = a) :
    ∑ b, w b * (r b-a) = 0 := by
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hw, ha, one_mul, sub_self]

/-- The averaged Jensen gap is a conditional information contribution. -/
theorem entropy_gap (w r : β → ℝ) (a : ℝ) (hw : ∑ b, w b = 1)
    (ha : ∑ b, w b * r b = a) :
    (∑ b, w b * (G (r b)-G a)) =
      ∑ b, w b * r b * (log (r b)-log a) := by
  have t := congrArg (fun x : ℝ => x * (log a-1)) (centre w r a hw ha)
  dsimp only at t
  rw [sum_mul, zero_mul] at t
  rw [← sub_eq_zero]
  rw [← sum_sub_distrib]
  refine Eq.trans (sum_congr rfl fun b _ => ?_) t
  unfold G
  ring

theorem sq_gap (w r : β → ℝ) (a : ℝ) (hw : ∑ b, w b = 1)
    (ha : ∑ b, w b * r b = a) :
    (∑ b, w b * ((1-r b)^2-(1-a)^2)) =
      ∑ b, w b * (r b-a)^2 := by
  have t := congrArg (fun x : ℝ => x * (2*a-2)) (centre w r a hw ha)
  dsimp only at t
  rw [sum_mul, zero_mul] at t
  rw [← sub_eq_zero, ← sum_sub_distrib]
  refine Eq.trans (sum_congr rfl fun b _ => ?_) t
  ring

theorem gain (w r : β → ℝ) (a : ℝ) (hw : ∑ b, w b = 1)
    (hn : ∀ b, 0 ≤ w b) (hr : ∀ b, 0 ≤ r b) (hr' : ∀ b, r b ≤ 1)
    (ha : ∑ b, w b * r b = a) :
    0 ≤ (∑ b, w b * ((1-r b)^2-(1-a)^2)) ∧
    (∑ b, w b * ((1-r b)^2-(1-a)^2)) ≤ 2*∑ b, w b * (G (r b)-G a) := by
  have ha0 : 0 ≤ a := ha ▸ sum_nonneg (fun b _ => mul_nonneg (hn b) (hr b))
  have ha1 : a ≤ 1 := by
    rw [← ha, ← hw]
    exact sum_le_sum fun b _ => mul_le_of_le_one_right (hn b) (hr' b)
  rw [sq_gap w r a hw ha, entropy_gap w r a hw ha]
  refine ⟨sum_nonneg fun b _ => mul_nonneg (hn b) (sq_nonneg _), ?_⟩
  rw [← sub_zero (2 * ∑ b, w b * r b * (log (r b) - log a)),
      ← mul_zero (2 : ℝ), ← centre w r a hw ha, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun b _ => ?_
  by_cases hb : w b = 0
  · simp [hb]
  have t := quadratic (r b) a (hr b) ha0 (hr' b) ha1
    (fun h => zero_support w r hn hr b hb (ha.trans h))
  linarith only [mul_le_mul_of_nonneg_left t (hn b)]

theorem bayes_log (w r a : ℝ) (hs : a = 0 → w*r = 0) :
    w*r*(log r - log a) = w*r*(log (w*r/a) - log w) := by
  by_cases h : w*r = 0
  · simp [h]
  rw [log_div h (mt hs h), log_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)]
  ring

/-- At a fixed observation, w is the distribution of the label, and r b i
is the conditional probability of site i being noise given label b.
The three sums give k times the entropy-functional gain, m times the
information in the deletion, and m times the label entropy drop. -/
theorem label_cost (w : β → ℝ) (r : β → ι → ℝ) (q : ι → ℝ) (m : ℝ)
    (hw : ∑ b, w b = 1) (hn : ∀ b, 0 ≤ w b) (hr : ∀ b i, 0 ≤ r b i)
    (hq : ∀ i, ∑ b, w b * r b i = q i) (hm : ∀ b, ∑ i, r b i = m) :
    let gap := ∑ b, w b * ∑ i, (G (r b i)-G (q i))
    let info := ∑ b, ∑ i, w b*r b i*(log (r b i)-log (q i))
    let drop := (∑ b, ∑ i, w b*r b i*log (w b*r b i/q i)) -
      m * ∑ b, w b * log (w b)
    gap = info ∧ info = drop := by
  dsimp only
  constructor
  · simp only [mul_sum]
    rw [sum_comm, sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun b i => w b*r b i*(log (r b i)-log (q i)))]
    exact sum_congr rfl fun i _ => entropy_gap w (fun b => r b i) (q i) hw (hq i)
  · rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun b _ => ?_
    have h : m*(w b*log (w b)) = ∑ i, w b*r b i*log (w b) := by
      rw [← sum_mul, ← mul_sum, hm b]
      ring
    rw [h, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sub]
    apply bayes_log
    intro hi
    have t := (sum_eq_zero_iff_of_nonneg
      (fun c _ => mul_nonneg (hn c) (hr c i))).mp ((hq i).trans hi)
    exact t b (mem_univ b)

/-- Both inequalities in (17.4), at a fixed observation, scaled by k. -/
theorem label_gain (w : β → ℝ) (r : β → ι → ℝ) (q : ι → ℝ)
    (hw : ∑ b, w b = 1) (hn : ∀ b, 0 ≤ w b)
    (hr : ∀ b i, 0 ≤ r b i) (hu : ∀ b i, r b i ≤ 1)
    (hq : ∀ i, ∑ b, w b * r b i = q i) :
    let d := ∑ i, ∑ b, w b * ((1-r b i)^2-(1-q i)^2)
    0 ≤ d ∧ d ≤ 2 * ∑ i, ∑ b, w b * (G (r b i)-G (q i)) := by
  have t := fun i => gain w (fun b => r b i) (q i) hw hn
     (fun b => hr b i) (fun b => hu b i) (hq i)
  dsimp only
  constructor
  · exact sum_nonneg fun i _ => (t i).1
  · rw [mul_sum]
    exact sum_le_sum fun i _ => (t i).2

theorem cost_sum (h d : ℕ → ℝ) (n : ℕ)
    (hd : ∀ i < n, d i = h (i+1)-h i) :
    ∑ i ∈ Finset.range n, d i = h n-h 0 := by
  rw [← sum_range_sub h n]
  exact sum_congr rfl fun i hi => hd i (mem_range.mp hi)

/-- Moving-test identity used before (17.11), with the common factor
m*k cleared and any post-deletion test values psi' j. -/
theorem moving_test (p : β → ℝ) (y : β → ι → ℝ) (m k : ℝ)
    (f : ι → ℝ) (psi : ℝ) (psi' : ι → ℝ)
    (hp : ∑ b, p b = 1) (hn : ∀ b, 0 ≤ p b)
    (hy : ∀ b i, 0 ≤ y b i) (hm : ∀ b, ∑ i, y b i = m) :
    let q := marg p y
    let z := joint p y
    let before := ∑ i, f i * G (q i)
    let after := fun j => ∑ i, f i * G (z j i / q j)
    (∑ j, q j * (psi' j * after j - psi * before)) =
      psi * (∑ i, f i * ∑ b, p b * y b i *
        (score k (fun j => z i j / q i) (y b) - score k q (y b))) +
      ∑ j, q j * ((psi' j-psi)*after j) := by
  dsimp only
  rw [← (conditional_exchange p y m k f hp hn hy hm).1]
  conv_rhs => lhs; rw [mul_sum]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [mul_sub (f _) (G _) (G _), sum_sub_distrib]
  ring

/-- Characteristic test for the spatial score. The only hypothesis on
the density beyond nonvanishing is its normal logarithmic derivative. -/
theorem characteristic (rho phi : ℝ → ℝ) (x z d : ℝ)
    (hr : HasDerivAt rho d (x+z))
    (hp : HasDerivAt phi (-z * phi z) z) (hn : phi z ≠ 0) :
    deriv (fun v => rho (x+v)/phi v) z -
      z * (rho (x+z)/phi z) -
      deriv (fun u => rho (u+z)/phi z) x = 0 := by
  have hx : HasDerivAt (fun v : ℝ => x+v) 1 z := (hasDerivAt_id z).const_add x
  have hz : HasDerivAt (fun u : ℝ => u+z) 1 x := (hasDerivAt_id x).add_const z
  have t : HasDerivAt (fun v => rho (x+v)) (d*1) z := hr.comp z hx
  have s : HasDerivAt (fun u => rho (u+z)) (d*1) x := hr.comp x hz
  rw [(t.div hp hn).deriv, (s.div_const (phi z)).deriv]
  field_simp
  ring

end
end LogRefinement
