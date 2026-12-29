import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Set.Countable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Order and size of the jumps in the limiting edge density. -/
namespace Conditioning.EdgeTies
open Finset

/-- Strict decreasing differences order every pair of maximizers,
provided a position cannot maximize at two parameters. -/
theorem order_peaks {U : ℝ → ℝ → ℝ} {c d x y : ℝ}
    (hd : x < y → U d y - U d x < U c y - U c x)
    (hx : U c y ≤ U c x) (hy : U d x ≤ U d y) (hne : x ≠ y) :
    y < x := by
  rcases lt_or_gt_of_ne hne with h|h
  · linarith [hd h]
  · exact h

/-- Ordered closed spans have at most countably many nontrivial members. -/
theorem countable_spans {J : Set ℝ} (a b : ℝ → ℝ)
    (hord : ∀ x ∈ J, ∀ y ∈ J, x < y → b y ≤ a x) :
    {x ∈ J | a x < b x}.Countable := by
  let S (q : ℚ) := {x ∈ J | a x < q ∧ (q : ℝ) < b x}
  have hs : ∀ q, (S q).Subsingleton := by
    intro q x hx y hy
    obtain ⟨hxJ,ha,hb⟩ := hx
    obtain ⟨hyJ,hc,hd⟩ := hy
    rcases lt_trichotomy x y with h|h|h
    · linarith [hord x hxJ y hyJ h]
    · exact h
    · linarith [hord y hyJ x hxJ h]
  apply (Set.countable_iUnion (fun q => (hs q).countable)).mono
  rintro x ⟨hx,h⟩
  obtain ⟨q,h1,h2⟩ := exists_rat_btwn h
  exact Set.mem_iUnion.mpr ⟨q,hx,h1,h2⟩

/-- The inverse parameter displacement and spatial slope change. -/
theorem displacement {d delta t k : ℝ} (hd : 0 < d)
    (h : d * |delta| ≤ |t|) (hk : |t| ≤ k) : |delta| ≤ k/d :=
  (le_div_iff₀ hd).mpr (by rw [mul_comm]; exact h.trans hk)

/-- Positive leading term forces a crossing in a short gap. -/
theorem crossing {v cost e r : ℝ} (hv : 0 < v) (he : e < 1)
    (hr : |r| ≤ e*v) (h : 0 = v-cost+r) : 0 < cost := by
  have := (abs_le.mp hr).1
  nlinarith

/-- Gap scale with a relative remainder. -/
theorem gap_error {v cost e r : ℝ} (hv : 0 < v)
    (hr : |r| ≤ e*v) (h : 0 = v-cost+r) : |cost/v-1| ≤ e := by
  rw [show cost/v-1 = r/v by field_simp; linarith, abs_div, abs_of_pos hv]
  exact (div_le_iff₀ hv).mpr hr

/-- Both endpoints of the mass estimate on one subdivision. -/
theorem piece {h s B L m a r e : ℝ}
    (hB : 0 < B) (hs : B*s ≤ h) (hL : 0 ≤ L) (he : 0 ≤ e)
    (ha : 0 ≤ a) (hc : a ≤ (1+e)*s*L)
    (hr : |r| ≤ e*h*L) (hm : m = h*L-a+r) :
    (1-e-(1+e)/B)*h*L ≤ m ∧ m ≤ (1+e)*h*L := by
  obtain ⟨h1,h2⟩ := abs_le.mp hr
  refine ⟨?_,by linarith⟩
  have hh : s ≤ h/B := (le_div_iff₀ hB).mpr (by rwa [mul_comm])
  have h3 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ 1+e)) hL
  have eq : (1+e)*(h/B)*L = ((1+e)/B)*h*L := by ring
  rw [eq] at h3
  linarith

/-- Turn upper and lower bounds on long pieces into a bound on the
    gauge cost of the whole cover. The total mass of scraps is at most δ. -/
theorem subdivision {ι : Type*} (S : Finset ι) (h m : ι → ℝ)
    (L low high R D total δ : ℝ)
    (hD : D = (∑ i ∈ S, h i) + R)
    (ht : 0 ≤ total - ∑ i ∈ S, m i)
    (ht' : total - ∑ i ∈ S, m i ≤ δ)
    (hlo : ∀ i ∈ S, low*(h i*L) ≤ m i)
    (hhi : ∀ i ∈ S, m i ≤ high*(h i*L)) :
    low*((D-R)*L) ≤ total ∧ total ≤ high*((D-R)*L)+δ := by
  rw [hD, add_sub_cancel_right, sum_mul, mul_sum, mul_sum]
  constructor
  · exact (sum_le_sum hlo).trans (by linarith)
  · have := sum_le_sum hhi
    linarith

/-- Two fractions with determinant of absolute value at least one cannot lie in a gap shorter than the reciprocal product. -/
theorem separated {a b x y h : ℝ} (hb : 0 < b) (hy : 0 < y)
    (hd : 1 ≤ |a*y-x*b|) (hs : |a/b-x/y| ≤ h) : 1 ≤ h*(b*y) := by
  have eq : (a/b-x/y)*(b*y) = a*y-x*b := by field_simp; ring
  rw [← eq, abs_mul, abs_of_pos (mul_pos hb hy)] at hd
  exact hd.trans (mul_le_mul_of_nonneg_right hs (mul_pos hb hy).le)

/-- Algebra of the threshold inversion, with L = log(1/s). -/
theorem threshold {A s L B M : ℝ} (ha : 0 < A) (hs : 0 < s) (hl : 0 < L)
    (hb : B^2 = 2/(A*s*L)) :
    A*M*B^2/(4*(L/2)) = M/(s*L^2) := by
  rw [hb]
  field_simp
  ring

/-- The logarithmic normalisation of the neighbourhood length. -/
theorem tube {M D r n L δ : ℝ}
    (hl : 0 ≤ L) (hr : 0 ≤ r) (hn : 0 ≤ n)
    (hd : |D*L-M| ≤ δ) (he : 2*r*(1+n)*L ≤ δ) :
    |(2*r+D+2*r*n)*L-M| ≤ 2*δ := by
  have h : 0 ≤ 2*r*(1+n)*L := by positivity
  obtain ⟨h1,h2⟩ := abs_le.mp hd
  rw [abs_le]
  constructor <;> linarith

/-- A mesh certificate uses a lower bound for the change of value on
    each complete cell, and the worse endpoint of that bound within
    a partial cell. Both directions can be parameterized by distance. -/
theorem mesh_margin (value loss : ℕ → ℝ) (n : ℕ)
    (step : ∀ i < n, loss i ≤ value (i+1) - value i)
    (k : ℕ) (hk : k < n) {u v margin : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (partial_cell : value k + u * loss k ≤ v)
    (cert : margin ≤ (∑ i ∈ range k, loss i) + min 0 (loss k)) :
    margin ≤ v - value 0 := by
  have hs : (∑ i ∈ range k, loss i) ≤ value k - value 0 := by
    rw [← sum_range_sub value k]
    exact sum_le_sum (fun i hi => step i (lt_trans (mem_range.mp hi) hk))
  have hp : min 0 (loss k) ≤ u * loss k := by
    rcases le_total 0 (loss k) with h|h
    · exact (min_le_left _ _).trans (mul_nonneg hu h)
    · exact (min_le_right _ _).trans (by nlinarith)
  linarith

/-- Bound on the total mass of discarded short intervals from a
    uniform modulus bound, before taking the limit. -/
theorem remnants {ι : Type*} (S : Finset ι) (mass : ι → ℝ) (s : ℝ)
    (hc : ∀ i ∈ S, mass i ≤ s*Real.log (1/s)) :
    ∑ i ∈ S, mass i ≤ (S.card:ℝ)*s*Real.log (1/s) := by
  simpa only [sum_const, nsmul_eq_mul, mul_assoc] using sum_le_sum hc

end Conditioning.EdgeTies
