import RandomGrid.AxisLaw

/-! The labelled pushforward ρ and the pairing of a continuum test
with ρ and ξ. -/
namespace RandomGrid.Directions
open Real MeasureTheory Finset
noncomputable section

def project (w : Axis × Box) : Screen :=
  (w.1,⟨ray w.1.1 w.2 w.1.2,ray_mem w.2.property w.1.1 w.1.2.property⟩)

theorem project_continuous : Continuous project := by
  have hh : Continuous (fun z : Label × (Angle × Box) => ray z.1 z.2.2 z.2.1) := by
    rw [continuous_prod_of_discrete_left]
    rintro ⟨s,m⟩
    cases s <;> cases m <;> simp only [ray,form,Bool.false_eq_true,if_true,if_false] <;> fun_prop
  apply Continuous.prodMk continuous_fst
  exact Continuous.subtype_mk (hh.comp
    (show Continuous (fun w : Axis × Box => (w.1.1,w.1.2,w.2)) by fun_prop)) _

def rho (μ : Measure Box) := (angles.prod μ).map project

instance rho_prob (μ : Measure Box) [IsProbabilityMeasure μ] : IsProbabilityMeasure (rho μ) :=
  isProbabilityMeasure_map project_continuous.measurable.aemeasurable

def evaluate (T : Test) (s : Screen) := T s.1.1 s.1.2 s.2

variable {T : Test} {B K : ℝ}

theorem Admissible.continuous_eval (ht : Admissible T B K) : Continuous (evaluate T) := by
  have hh : Continuous (fun z : Label × (Angle × Height) => T z.1 z.2.1 z.2.2) := by
    rw [continuous_prod_of_discrete_left]
    intro l
    have hk := ht.lip
    apply LipschitzWith.continuous (K := ⟨2*K,by positivity⟩)
    apply LipschitzWith.of_dist_le_mul
    rintro ⟨y,z⟩ ⟨r,s⟩
    change dist (T l y z) (T l r s) ≤ (2*K)*dist (y,z) (r,s)
    rw [Real.dist_eq,Prod.dist_eq,Subtype.dist_eq,Subtype.dist_eq,Real.dist_eq,Real.dist_eq]
    refine (ht.diff l _ y.property _ z.property _ r.property _ s.property).trans ?_
    rw [mul_comm (2:ℝ),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hk
    linarith [le_max_left |y.val-r.val| |z.val-s.val|,le_max_right |y.val-r.val| |z.val-s.val|]
  exact hh.comp (show Continuous (fun s : Screen => (s.1.1,s.1.2,s.2)) by fun_prop)

theorem regular_angle {F : LabelField} (hf : ∀ l, Regular (F l) B K) :
    Continuous (fun a : Axis => F a.1 a.2.val) := by
  rw [continuous_prod_of_discrete_left]
  intro l
  apply LipschitzWith.continuous (K := ⟨K,(hf l).lip⟩)
  apply LipschitzWith.of_dist_le_mul
  intro y z
  simpa only [Real.dist_eq,Subtype.dist_eq] using (hf l).diff _ y.property _ z.property

theorem Admissible.cubic_integral (ht : Admissible T B K) :
    (∫ s, evaluate T s ^ 3 ∂xi) = average (cubeMean T) := by
  have hh := ht.continuous_eval.pow 3
  rw [xi,integral_prod _ (hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    ← angle_integral _ (regular_angle ht.cube_regular)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun a => height_integral (fun z => T a.1 a.2 z ^ 3))

theorem Admissible.square_integral (ht : Admissible T B K) (μ : Measure Box)
    [IsFiniteMeasure μ] :
    (∫ s, evaluate T s ^ 2 ∂rho μ) = ∫ x : Box, average (traceSq T x) ∂μ := by
  have hh := ht.continuous_eval.pow 2
  rw [rho,integral_map project_continuous.measurable.aemeasurable hh.aestronglyMeasurable,
    integral_prod_symm (fun x => evaluate T (project x)^2) ((hh.comp project_continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x =>
    angle_integral _ (regular_angle (ht.trace x.property)))

theorem Admissible.pairing (ht : Admissible T B K) (μ : Measure Box)
    [IsProbabilityMeasure μ] :
    (∫ x, payoff T x ∂μ) = constant * (3*(∫ s, evaluate T s ^ 2 ∂rho μ) -
      2*(∫ s, evaluate T s ^ 3 ∂xi)) := by
  rw [ht.square_integral,ht.cubic_integral]
  unfold payoff
  rw [integral_sub (ht.continuous_potential.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (integrable_const _),integral_const]
  simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul,potential,penalty]
  rw [integral_const_mul]
  ring

end
end RandomGrid.Directions
