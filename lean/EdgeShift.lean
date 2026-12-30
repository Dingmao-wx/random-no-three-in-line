import Mathlib.Data.Nat.PrimeFin
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Lattice bounds and strict loss of variation in Sections 7 and 8. -/
noncomputable section
namespace EdgeShift
open MeasureTheory Filter
/-- The defect of v · b modulo h is an integer even for irrational frequencies. -/
theorem defect_bound (x y a b h j : ℤ) (α β : ℝ) :
    |((x*a + y*b - h*j : ℤ) : ℝ)| ≤
      |(x:ℝ)| * |a - h*α| + |(y:ℝ)| * |b - h*β| +
      |(h:ℝ)| * |x*α + y*β - j| := by
  have e : ((x*a + y*b - h*j : ℤ) : ℝ) =
      x*(a - h*α) + y*(b - h*β) + h*(x*α + y*β - j) := by
    push_cast
    ring
  rw [e, ← abs_mul, ← abs_mul, ← abs_mul]
  exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)

/-- A coordinate version of the simultaneous short-vector constraint in (7.7). -/
theorem forced_congruence (x y a b h j : ℤ) (α β S T N : ℝ) (hN : 0 < N)
    (hv : |(x:ℝ)| + |(y:ℝ)| ≤ S) (hh : |(h:ℝ)| ≤ T)
    (ha : |a - h*α| ≤ T/N) (hb : |b - h*β| ≤ T/N)
    (hj : |x*α + y*β - j| ≤ S/N) (hst : 2*S*T < N) :
    h ∣ x*a + y*b := by
  have hh' := abs_nonneg (h:ℝ)
  have hT := hh'.trans hh
  have bound : |((x*a + y*b - h*j : ℤ) : ℝ)| < 1 := by
    apply lt_of_le_of_lt (defect_bound x y a b h j α β)
    have hx := mul_le_mul_of_nonneg_left ha (abs_nonneg (x:ℝ))
    have hy := mul_le_mul_of_nonneg_left hb (abs_nonneg (y:ℝ))
    have hz := mul_le_mul hh hj (abs_nonneg _) hT
    apply lt_of_le_of_lt _ ((div_lt_iff₀ hN).mpr (show 2*S*T < 1*N by simpa using hst))
    have hw := mul_le_mul_of_nonneg_right hv (div_nonneg hT hN.le)
    simp only [div_eq_mul_inv] at hx hy hz hw ⊢
    linarith only [hx, hy, hz, hw]
  have hi : |x*a + y*b - h*j| < (1:ℤ) := by exact_mod_cast bound
  exact ⟨j, sub_eq_zero.mp (Int.abs_lt_one_iff.mp hi)⟩

/-- Two components of the cross product, with signed determinant in the third. -/
theorem normal_vector (a b c d j k n α β : ℝ) :
    (b*(n*(c*α+d*β-k)) - d*(n*(a*α+b*β-j)),
     c*(n*(a*α+b*β-j)) - a*(n*(c*α+d*β-k))) =
    (n*(d*j-b*k-(a*d-b*c)*α), n*(a*k-c*j-(a*d-b*c)*β)) := by
  apply Prod.ext <;> simp only <;> ring

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- Strict contraction on one cell with negative integral and a positive region. -/
theorem cell_loss {μ : Measure Ω} {f : Ω → ℝ} (hf : Integrable f μ)
    (hm : (∫ x, f x ∂μ) < 0) (hp : 0 < μ {x | 0 < f x}) :
    |∫ x, f x ∂μ| < ∫ x, |f x| ∂μ := by
  have he : 0 < μ (Function.support (fun x => |f x| + f x)) := by
    refine hp.trans_le (measure_mono ?_)
    intro x hx
    change 0 < f x at hx
    change |f x| + f x ≠ 0
    linarith [abs_nonneg (f x)]
  have hpos := (integral_pos_iff_support_of_nonneg
    (fun x => show 0 ≤ |f x| + f x by linarith [neg_le_abs (f x)])
    (hf.abs.add hf)).mpr he
  simp only [Pi.add_apply, integral_add hf.abs hf] at hpos
  rw [abs_of_neg hm]
  linarith

/-- Countably many cells with the probability weight absorbed into each measure.
No independence assumption on the coordinates of a cell label is needed. -/
theorem array_loss (μ : ι → Measure Ω) (f : ι → Ω → ℝ)
    (hf : ∀ i, Integrable (f i) (μ i))
    (hz : HasSum (fun i => ∫ x, f i x ∂(μ i)) 0)
    (hp : ∃ i, 0 < ∫ x, f i x ∂(μ i))
    (hr : ∀ i, (∫ x, f i x ∂(μ i)) < 0 → 0 < μ i {x | 0 < f i x})
    {a b : ℝ} (ha : HasSum (fun i => |∫ x, f i x ∂(μ i)|) a)
    (hb : HasSum (fun i => ∫ x, |f i x| ∂(μ i)) b) : a / 2 < b / 2 := by
  have hn : ∃ i, (∫ x, f i x ∂(μ i)) < 0 := by
    by_contra! h
    obtain ⟨i, hi⟩ := hp
    exact (lt_irrefl (0 : ℝ)) (hasSum_lt h hi hasSum_zero hz)
  obtain ⟨i, hi⟩ := hn
  have hle : ∀ k, |∫ x, f k x ∂(μ k)| ≤ ∫ x, |f k x| ∂(μ k) :=
    fun k => abs_integral_le_integral_abs
  have h := hasSum_lt hle (cell_loss (hf i) hi (hr i hi)) ha hb
  linarith

/-- Transfer an overlap lower bound to an absolute error, allowing overshoot. -/
theorem overlap_bound {μ : Measure Ω} {x y t e : Ω → ℝ}
    (hx : Integrable x μ) (hy : Integrable y μ)
    (ht : Integrable t μ) (he : Integrable e μ)
    (h₁ : ∀ w, t w - e w ≤ x w) (h₂ : ∀ w, t w - e w ≤ y w) :
    (∫ w, |x w - y w| ∂μ) ≤ (∫ w, x w ∂μ) + (∫ w, y w ∂μ)
      - 2 * ((∫ w, t w ∂μ) - ∫ w, e w ∂μ) := by
  have h := integral_mono (hx.sub hy).abs
    (((hx.add hy).sub (ht.sub he)).sub (ht.sub he)) (by
      intro w
      simp only [Pi.sub_apply, Pi.add_apply]
      exact abs_le.mpr ⟨by linarith [h₁ w], by linarith [h₂ w]⟩)
  rw [show (fun w => |x w - y w|) = (fun w => |(x-y) w|) from rfl]
  refine h.trans_eq ?_
  have isub {f g : Ω → ℝ} (h : Integrable f μ) (k : Integrable g μ) :
      (∫ w, (f-g) w ∂μ) = (∫ w, f w ∂μ) - ∫ w, g w ∂μ := integral_sub h k
  have iadd : (∫ w, (x+y) w ∂μ) = (∫ w, x w ∂μ) + ∫ w, y w ∂μ := integral_add hx hy
  rw [isub ((hx.add hy).sub (ht.sub he)) (ht.sub he), isub (hx.add hy) (ht.sub he),
    isub ht he, iadd]
  ring

open scoped Topology

/-- Removing an arbitrary family of cutoffs with asymptotically full mass.
The event where the lower approximation works need not be fixed in n. -/
theorem recover_mass {μ : ℕ → Measure Ω} {x y : ℕ → Ω → ℝ} {m : ℝ}
    (hx : ∀ n, Integrable (x n) (μ n)) (hy : ∀ n, Integrable (y n) (μ n))
    (mx : Tendsto (fun n => ∫ w, x n w ∂(μ n)) atTop (𝓝 m))
    (my : Tendsto (fun n => ∫ w, y n w ∂(μ n)) atTop (𝓝 m))
    (cut : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∃ t e : Ω → ℝ,
      Integrable t (μ n) ∧ Integrable e (μ n) ∧
      (∀ w, t w - e w ≤ x n w) ∧ (∀ w, t w - e w ≤ y n w) ∧
      m - δ < (∫ w, t w ∂(μ n)) - ∫ w, e w ∂(μ n)) :
    Tendsto (fun n => ∫ w, |x n w - y n w| ∂(μ n)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hδ : 0 < ε / 4 := by positivity
  have hm : m < m + ε / 4 := by linarith
  filter_upwards [cut (ε/4) hδ, mx.eventually (gt_mem_nhds hm),
    my.eventually (gt_mem_nhds hm)] with n h x' y'
  obtain ⟨t, e, ht, he, h₁, h₂, hl⟩ := h
  have hu := overlap_bound (hx n) (hy n) ht he h₁ h₂
  have hn : 0 ≤ ∫ w, |x n w - y n w| ∂(μ n) := integral_nonneg (fun _ => abs_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hn]
  change (∫ w, x n w ∂(μ n)) < m + ε / 4 at x'
  change (∫ w, y n w ∂(μ n)) < m + ε / 4 at y'
  linarith

/-- Count the distinct prime witnesses in a shift determinant exactly.
Subtracting the primes of e from the second set avoids double counting. -/
theorem shift_primes (d e x y z w : ℤ) (he : e ≠ 0) (hz : x*w-y*z ≠ 0) :
    (x*(d*y-e*w)-y*(d*x-e*z)).natAbs.primeFactors.card =
      e.natAbs.primeFactors.card +
        ((x*w-y*z).natAbs.primeFactors \ e.natAbs.primeFactors).card := by
  have h : x*(d*y-e*w)-y*(d*x-e*z) = -(e*(x*w-y*z)) := by ring
  rw [h, Int.natAbs_neg, Int.natAbs_mul, Nat.primeFactors_mul
    (Int.natAbs_ne_zero.mpr he) (Int.natAbs_ne_zero.mpr hz),
    ← Finset.union_sdiff_self_eq_union, Finset.card_union_of_disjoint Finset.disjoint_sdiff]

/-- Only one support can use a fixed exceptional direction in (7.8). -/
theorem transverse_product {x y u v a : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u)
    (ha : 0 ≤ a) (h₁ : x ≤ a + u) (h₂ : y ≤ a + v) (he : u*v = 0) :
    (x*y)^2 ≤ 2 * (a^4 + a^2 * (u^2 + v^2)) := by
  have hxy := mul_le_mul h₁ h₂ hy (add_nonneg ha hu)
  have hsq := pow_le_pow_left₀ (mul_nonneg hx hy) hxy 2
  apply hsq.trans
  rcases mul_eq_zero.mp he with h | h
  · subst u
    nlinarith [sq_nonneg (a^2 - a*v)]
  · subst v
    nlinarith [sq_nonneg (a^2 - a*u)]

/-- The cost of testing only the rare shifts. The summands may already
include the averaging weight. No sign conditions are required. -/
theorem rare_test {A : Type*} (R T : Finset A) (h : R ⊆ T)
    (p q m : A → ℝ) (c : ℝ) :
    (∑ i ∈ R, (p i - q i)) - (1-c) * (∑ i ∈ R, m i)
        - (∑ i ∈ T, |q i - c*m i|) ≤ ∑ i ∈ T, |p i - m i| := by
  have hb : (∑ i ∈ R, (p i - q i - (1-c)*m i)) ≤
      ∑ i ∈ R, (|p i - m i| + |q i - c*m i|) := by
    apply Finset.sum_le_sum
    intro i _
    linarith [le_abs_self (p i - m i), neg_le_abs (q i - c*m i)]
  have he := hb.trans (Finset.sum_le_sum_of_subset_of_nonneg h
    (fun i _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)))
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib] at he
  linarith

/-- Transfer from a lower bound for the omitted mass to an eventual
lower bound for the full error at the specified rate. -/
theorem rare_transfer {err omitted baseline tail rate loss : ℕ → ℝ} {c C : ℝ}
    (hc : 0 < c)
    (hr : ∀ᶠ n in atTop, 0 < rate n)
    (hb : Tendsto baseline atTop (𝓝 0)) (hb' : ∀ᶠ n in atTop, 0 ≤ baseline n)
    (ht : Tendsto (fun n => tail n / rate n) atTop (𝓝 0))
    (hl : ∀ᶠ n in atTop, loss n ≤ C * rate n)
    (ho : ∀ᶠ n in atTop, c * rate n ≤ omitted n)
    (he : ∀ᶠ n in atTop, omitted n - loss n * baseline n - tail n ≤ err n) :
    ∀ᶠ n in atTop, (c / 2) * rate n ≤ err n := by
  have h := (hb.const_mul C).add ht
  rw [mul_zero, zero_add] at h
  filter_upwards [hr, hb', hl, ho, he, h.eventually (gt_mem_nhds (half_pos hc))]
    with n hn hbn hln hon hen hsmall
  change C * baseline n + tail n / rate n < c / 2 at hsmall
  have hh := (div_lt_iff₀ hn).mp (show tail n / rate n < c / 2 - C * baseline n by linarith)
  linarith [mul_le_mul_of_nonneg_right hln hbn]

/-- A finite union estimate with no independence between directions.
For each direction the weight can be the divisor count of the determinant,
with weight zero at determinant zero. -/
theorem rare_cardinality {A B : Type*} (R V : Finset A) (S : Finset B)
    (u : A → B → ℝ) (k M : ℝ) (h : R ⊆ V)
    (hn : ∀ i ∈ V, ∀ b ∈ S, 0 ≤ u i b)
    (hr : ∀ i ∈ R, ∃ b ∈ S, k ≤ u i b)
    (ht : ∀ b ∈ S, ∑ i ∈ V, u i b ≤ M) :
    R.card * k ≤ S.card * M := by
  calc
    _ = ∑ _i ∈ R, k := by simp
    _ ≤ ∑ i ∈ R, ∑ b ∈ S, u i b := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨b, hb, hb'⟩ := hr i hi
      exact hb'.trans (Finset.single_le_sum (hn i (h hi)) hb)
    _ ≤ ∑ i ∈ V, ∑ b ∈ S, u i b := Finset.sum_le_sum_of_subset_of_nonneg h
          (fun i hi _ => Finset.sum_nonneg (hn i hi))
    _ = ∑ b ∈ S, ∑ i ∈ V, u i b := Finset.sum_comm
    _ ≤ ∑ _b ∈ S, M := Finset.sum_le_sum ht
    _ = _ := by simp

/-- Lower-tail estimate in both prime-counting arguments. The second
moment can be taken about any deterministic proxy for the mean. -/
theorem prime_tail {A : Type*} (V T : Finset A) (u : A → ℝ) (m t : ℝ)
    (h : T ⊆ V) (hm : t ≤ m) (hb : ∀ i ∈ T, u i ≤ t) :
    T.card * (m-t)^2 ≤ ∑ i ∈ V, (u i-m)^2 := by
  calc
    _ = ∑ _i ∈ T, (m-t)^2 := by simp
    _ ≤ ∑ i ∈ T, (u i-m)^2 := by
      apply Finset.sum_le_sum
      intro i hi
      rw [show (u i - m)^2 = (m - u i)^2 by ring]
      exact pow_le_pow_left₀ (sub_nonneg.mpr hm) (by linarith [hb i hi]) 2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg h (fun i _ _ => sq_nonneg _)

end EdgeShift
