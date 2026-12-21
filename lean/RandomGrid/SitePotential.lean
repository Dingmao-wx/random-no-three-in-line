import RandomGrid.TestField
import RandomGrid.TestBound

/-! The linear potential in the projection estimate, uniform in x. -/
namespace RandomGrid.Directions
open Real Finset
noncomputable section

def siteSum (n : ℕ) (δ : ℝ) (T : Test) (x : ℝ × ℝ) :=
  3/(n:ℝ)^2 * total n δ (traceSq T x)

def siteError (B K : ℝ) :=
  24*(directionBound (B^2) (6*B*K) + 6/π^2*B^2)

variable {n : ℕ} {δ B K : ℝ} {x : ℝ × ℝ} {T : Test}

theorem Admissible.site_error (ht : Admissible T B K) (hx : x ∈ square)
    (hn : 0 < n) (hd : 0 < δ) (hu : δ < 1/4) :
    |siteSum n δ T x - unitCost n * (1-3*δ) * potential T x| ≤
      siteError B K / (n:ℝ)^2 := by
  have hh := four_labels (ht.trace hx) hn hd hu
  have he := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 3/(n:ℝ)^2)
  rw [← abs_of_nonneg (by positivity : 0 ≤ 3/(n:ℝ)^2)] at he
  rw [← abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3/(n:ℝ)^2)] at he
  unfold siteSum unitCost potential siteError
  convert he using 1
  · congr 1
    ring
  · ring

theorem Admissible.potential_bound (ht : Admissible T B K) (hx : x ∈ square) :
    |potential T x| ≤ 3*constant*B^2 := by
  have hc : 0 ≤ 3*constant := by unfold constant; positivity
  rw [potential,abs_mul,abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left (average_bound (ht.trace hx)) hc

open Filter in
theorem Admissible.uniform_site (ht : Admissible T B K) (hd : 0 < δ) (hu : δ < 1/4)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ square,
      |siteSum n δ T x - unitCost n * (1-3*δ) * potential T x| ≤ unitCost n * ε := by
  filter_upwards [eventually_gt_atTop (0:ℕ),
    logN_top.eventually_gt_atTop (siteError B K / (6*ε))] with n hn hl
  intro y hy
  refine (ht.site_error hy hn hd hu).trans ?_
  rw [unitCost,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith [(div_lt_iff₀ (by positivity : 0 < 6*ε)).mp hl])
    (sq_nonneg _)

end
end RandomGrid.Directions
