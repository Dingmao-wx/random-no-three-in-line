import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Cylinder probabilities and the transfer of null sets in Section 8.4. -/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace Conditioning.EdgeMetric

def tail (t : ℝ) (j : ℕ) : ℝ := (1+t)/(j+1+t)
def digit (t : ℝ) (j : ℕ) : ℝ := (1+t)/((j+1+t)*(j+2+t))

theorem digit_tail (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    digit t j = tail t j - tail t (j+1) := by
  unfold digit tail
  push_cast
  rw [show (j:ℝ)+1+1+t=j+2+t by ring]
  field_simp
  ring

theorem allowed (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∑ j ∈ Finset.range m, digit t j = 1-tail t m := by
  simp_rw [fun j => digit_tail j ht]
  rw [Finset.sum_range_sub']
  simp [tail, div_self (by positivity : 1+t ≠ 0)]

theorem length_ratio (j : ℕ) {q v : ℝ} (hq : 0 < q) (hv : 0 ≤ v) :
    let q' := (j+1:ℝ)*q+v
    (1 / (q'*(q'+q))) = (1/(q*(q+v))) * digit (v/q) j := by
  dsimp only [digit]
  field_simp
  ring

theorem renormalize (p r : ℕ → ℝ) (n : ℕ)
    (hr : ∀ i < n, r i < 1) :
    (∏ i ∈ Finset.range n, p i) =
    (∏ i ∈ Finset.range n, p i / (1-r i)) * ∏ i ∈ Finset.range n, (1-r i) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro i hi
  exact (div_mul_cancel₀ _ (sub_ne_zero.mpr (hr i (Finset.mem_range.mp hi)).ne')).symm

theorem survival (r : ℕ → ℝ) (n : ℕ) {scale C : ℝ}
    (hs : 0 < scale) (hr : ∀ i < n, r i ≤ 1)
    (hh : Real.log scale - C ≤ ∑ i ∈ Finset.range n, r i) :
    scale * ∏ i ∈ Finset.range n, (1-r i) ≤ Real.exp C := by
  have h : (∏ i ∈ Finset.range n, (1-r i)) ≤ Real.exp (-(∑ i ∈ Finset.range n, r i)) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_le_prod (fun i hi => sub_nonneg.mpr (hr i (Finset.mem_range.mp hi))) ?_
    intro i _
    linarith [Real.add_one_le_exp (-r i)]
  calc
    _ ≤ scale * Real.exp (-(∑ i ∈ Finset.range n, r i)) := mul_le_mul_of_nonneg_left h hs.le
    _ = Real.exp (Real.log scale - ∑ i ∈ Finset.range n, r i) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hs]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

theorem cylinder_cost {width K Q scale C : ℝ} (r : ℕ → ℝ) (n : ℕ)
    (hk : 0 ≤ K) (hq : 0 ≤ Q) (hs : 0 < scale) (hr : ∀ i < n, r i ≤ 1)
    (hh : Real.log scale - C ≤ ∑ i ∈ Finset.range n, r i)
    (hw : width ≤ K * scale * (Q * ∏ i ∈ Finset.range n, (1-r i))) :
    width ≤ K * Real.exp C * Q := by
  have h := mul_le_mul_of_nonneg_left (survival r n hs hr hh) (mul_nonneg hk hq)
  exact hw.trans (by linarith only [h])

theorem null_transfer {E : Set ℝ} {K : ℝ} (hk : 0 < K)
    (cover : ∀ ε : ℝ≥0∞, 0 < ε → ∃ a b Q : ℕ → ℝ,
      E ⊆ ⋃ i, Set.Icc (a i) (b i) ∧
      (∀ i, b i - a i ≤ K * Q i) ∧ (∑' i, ENNReal.ofReal (Q i)) ≤ ε) :
    volume E = 0 := by
  apply le_antisymm _ bot_le
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  have h0 := ENNReal.ofReal_pos.mpr hk
  obtain ⟨a,b,Q,hE,hb,hq⟩ := cover ((ENNReal.ofReal K)⁻¹ * ε) (ENNReal.mul_pos (ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top).ne' (by exact_mod_cast hε.ne'))
  calc
    _ ≤ volume (⋃ i, Set.Icc (a i) (b i)) := measure_mono hE
    _ ≤ ∑' i, volume (Set.Icc (a i) (b i)) := measure_iUnion_le _
    _ ≤ ∑' i, ENNReal.ofReal K * ENNReal.ofReal (Q i) := by
      refine ENNReal.tsum_le_tsum (fun i => ?_)
      rw [Real.volume_Icc, ← ENNReal.ofReal_mul hk.le]
      exact ENNReal.ofReal_le_ofReal (hb i)
    _ ≤ 0 + (ε : ℝ≥0∞) := by
      rw [ENNReal.tsum_mul_left, zero_add]
      refine (mul_le_mul_of_nonneg_left hq bot_le).trans ?_
      rw [← mul_assoc, ENNReal.mul_inv_cancel h0.ne' ENNReal.ofReal_ne_top, one_mul]


/-- If curvature beats any fixed quadratic, this bounds the displacement
    by any prescribed multiple of the parameter change. -/
theorem motion {K C d h : ℝ} (hd : 0 ≤ d) (hh : 0 ≤ h) (hc : 0 ≤ C)
    (lower : K*d^2 ≤ C*h*d) : K*d ≤ C*h := by
  rcases hd.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; exact mul_nonneg hc hh
  apply le_of_mul_le_mul_right _ h0
  linarith only [lower]

theorem sparse_countable {S : Set ℝ}
    (h : ∀ x ∈ S, ∃ r : ℝ, 0 < r ∧ ∀ y ∈ S, |y-x| < r → y = x) :
    S.Countable := by
  let U := fun p : ℚ × ℚ => S ∩ Set.Ioo (p.1:ℝ) (p.2:ℝ)
  let W := fun p : ℚ × ℚ => {x | x ∈ U p ∧ ∀ y ∈ U p, y = x}
  have hw (p : ℚ × ℚ) : (W p).Subsingleton := by
    intro x hx y hy
    exact hy.2 x hx.1
  apply (Set.countable_iUnion (fun p => (hw p).countable)).mono
  intro x hx
  obtain ⟨r,hr,he⟩ := h x hx
  obtain ⟨a,ha,ha'⟩ := exists_rat_btwn (show x-r < x by linarith)
  obtain ⟨b,hb,hb'⟩ := exists_rat_btwn (show x < x+r by linarith)
  refine Set.mem_iUnion.mpr ⟨(a,b), ⟨hx,ha',hb⟩, ?_⟩
  intro y hy
  obtain ⟨hs,h1,h2⟩ := hy
  change (a:ℝ) < y at h1
  change y < (b:ℝ) at h2
  exact he y hs (abs_lt.mpr (by constructor <;> linarith))

/-- On a fixed tie stratum the next nonzero derivative gives a linear
    lower bound in the parameter, incompatible with sharp peak motion. -/
theorem countable_ties {S : Set ℝ} (d : ℝ → ℝ → ℝ)
    (hs : ∀ x ∈ S, ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧
      ∀ y ∈ S, |y-x| < r → |y-x| ≤ C*d x y)
    (hm : ∀ x ∈ S, ∀ K : ℝ, 0 < K → ∃ r : ℝ, 0 < r ∧
      ∀ y ∈ S, |y-x| < r → K*d x y ≤ |y-x|) : S.Countable := by
  apply sparse_countable
  intro x hx
  obtain ⟨C,r,hc,hr,hg⟩ := hs x hx
  obtain ⟨s,hs',hp⟩ := hm x hx (C+1) (by linarith)
  refine ⟨min r s, lt_min hr hs', ?_⟩
  intro y hy h
  have h1 := hg y hy (lt_min_iff.mp h).1
  have h2 := hp y hy (lt_min_iff.mp h).2
  have hd : d x y ≤ 0 := by linarith
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (h1.trans (mul_nonpos_of_nonneg_of_nonpos hc hd)))


/-- Upper gauge bound after splitting according to the last bad prefix.
    w is the ordinary probability of each surviving terminal cell,
    and mass records the earlier exceptional cylinder weights.
    The disjoint pieces are indexed by their start of the final good run. -/
theorem last_bad_sum {ι : Type*} (S : Finset ι) (w mass : ι → ℝ) (n C : ℝ)
    (run : ι → ℝ)
    (h : ∀ i ∈ S, n * w i ≤ C * run i * mass i) :
    n * (∑ i ∈ S, w i) ≤ C * ∑ i ∈ S, run i * mass i := by
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  simpa only [mul_assoc] using h i hi

/-- A reflected displacement at a maximum gives a uniform digit ceiling
    from the integrated comparison at a rational crossing.
    hcross is the integrated slope bound with the maximum inequality. -/
theorem reflection_ceiling {L Y A C e b c M : ℝ}
    (ha : 0 < A) (hC : 0 < C) (he : 0 < e)
    (hb : 0 < b) (hc : 0 ≤ c)
    (hY : Y = 1 / (2*A*b^2*e))
    (hcross : C*e/(b*(b+c)) ≤ 2*A*C*e^2*(L+M)) :
    Y*b/(b+c) ≤ L+M := by
  rw [hY]
  have hbc : 0 < b+c := by positivity
  have h1 := (div_le_iff₀ (show 0 < b*(b+c) by positivity)).mp hcross
  apply (div_le_iff₀ hbc).mpr
  rw [div_mul_eq_mul_div, one_mul]
  apply (div_le_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_left _ (show 0 < C*e by positivity)
  linarith only [mul_le_mul_of_nonneg_right h1 hb.le]

/-- Tail probabilities vary slowly with the denominator ratio. -/
theorem probability_change (j : ℕ) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    |tail t j - tail u j| ≤ (j:ℝ)/(j+1)^2 * |t-u| := by
  have eq : tail t j - tail u j =
      ((j:ℝ)/((j+1+t)*(j+1+u))) * (t-u) := by
    unfold tail
    field_simp
    ring
  rw [eq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (j:ℝ)/((j+1+t)*(j+1+u)))]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  rw [pow_two]
  exact mul_le_mul (le_add_of_nonneg_right ht) (le_add_of_nonneg_right hu)
    (by positivity) (by positivity)

/-- Two components of the Lipschitz estimate for the digit operator. -/
theorem contraction {x y h motion change : ℝ}
    (hstep : |x-y| ≤ motion+change)
    (hm : motion ≤ (1/2+(1/2)*(1/4))*h)
    (hp : change ≤ (1/8+1/8)*h) : |x-y| ≤ (7/8)*h := by
  linarith

end Conditioning.EdgeMetric
