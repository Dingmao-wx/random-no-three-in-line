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

end EdgeShift
