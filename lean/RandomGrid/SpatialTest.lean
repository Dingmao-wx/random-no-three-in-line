import RandomGrid.PrimalMinimum

/-! A fixed test evaluated on a spatially varying sequence of
subprobabilities. Retain the payoff instead of taking a minimum over sites. -/
namespace RandomGrid.Directions
open Real Finset Tagged Coupling Filter Topology
noncomputable section
variable {n : ℕ} {δ B K : ℝ} {T : Test}

def siteBox (x : Letter n) : Box := ⟨embed x.1,embed_mem _⟩
def tally (w : Letter n → ℝ) (f : Box → ℝ) :=
  ∑ x ∈ alphabet (grid n), w x*f (siteBox x)

theorem Admissible.site_payoff (ht : Admissible T B K) (hd : 0 < δ) (hu : δ < 1/4) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ alphabet (grid n),
      (unitCost n * (1-3*δ) * payoff T (siteBox x) - unitCost n*(δ/4) +
        offset (family n δ) (assign n δ T) 0 ≤
          coefficient (family n δ) (PrimitiveLine.sites n) (assign n δ T) x) ∧
      (coefficient (family n δ) (PrimitiveLine.sites n) (assign n δ T) x ≤
        unitCost n * (3*constant*B^2+δ/8)) := by
  filter_upwards [eventually_gt_atTop (0:ℕ),ht.uniform_site hd hu (by positivity : 0 < δ/8),
    small_term (offsetError B K) (by positivity : 0 < δ/8)] with n hn hsite hoff
  intro x hx
  have hunit : 0 ≤ unitCost n := by have := logN_nn hn; unfold unitCost; positivity
  have hc := constant_pos
  have hf : 0 ≤ 1-3*δ := by linarith
  rw [coefficient_eq T x hx]
  have hx' := embed_mem x.1
  obtain ⟨ha,hb⟩ := abs_le.mp (hsite _ hx')
  constructor
  · change unitCost n * (1-3*δ) * (potential T (embed x.1) - Directions.penalty T) -
      unitCost n*(δ/4) + _ ≤ _
    linarith only [ha,hoff,ht.offset_error hn hd hu]
  · have hv := (abs_le.mp (ht.potential_bound hx')).2
    have hh := mul_le_mul_of_nonneg_left hv (mul_nonneg hunit hf)
    have hh' := mul_le_of_le_one_left (show 0 ≤ 3*constant*B^2 by positivity)
      (by linarith : 1-3*δ ≤ 1)
    linarith only [hb,hh,mul_le_mul_of_nonneg_left hh' hunit]

theorem average_site {a b U V X : ℝ} {f : Box → ℝ} {w g : Letter n → ℝ}
    (hw : ∀ x, 0 ≤ w x) (hm : (∑ x ∈ alphabet (grid n), w x) = a)
    (hU : 0 ≤ U)
    (hg : ∀ x ∈ alphabet (grid n), U*f (siteBox x)-V+b ≤ g x)
    (hf : a*X ≤ tally w f) :
    a*(U*X-V+b) ≤ ∑ x ∈ alphabet (grid n), w x*g x := by
  have ht := sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (hg x hx) (hw x))
  simp only [mul_add,mul_sub,mul_left_comm (w _) U,sum_add_distrib,sum_sub_distrib,
    ← sum_mul,← mul_sum,hm] at ht
  unfold tally at hf
  linarith only [ht,mul_le_mul_of_nonneg_left hf hU]

end
end RandomGrid.Directions
