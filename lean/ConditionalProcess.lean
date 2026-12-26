import PoissonMixture

/-! Conditioning on exactly k isolates, for every fixed k. -/
namespace Conditioning.Square
open Finset Real Filter Topology MeasureTheory RandomGrid
noncomputable section
open scoped Classical
variable {n : ℕ} {d : ℕ → ℝ} {v T : ℝ}

open Pattern Arrival
open scoped BoundedContinuousFunction

def countWeight (w : Finset (Point n) → ℝ) (k : ℕ) :=
  ∑ S ∈ (univ : Finset (Point n)).powerset.filter
    (fun S => (iso (triples n) S).card = k), w S

def layerMean (w : Finset (Point n) → ℝ) (F : FiniteMeasure EdgeSpace → ℝ) (k : ℕ) :=
  ∑ S ∈ (univ : Finset (Point n)).powerset.filter
    (fun S => (iso (triples n) S).card = k), w S * F (isolateMeasure S)

def conditionalMean (w : Finset (Point n) → ℝ) (F : FiniteMeasure EdgeSpace →ᵇ ℝ) (k : ℕ) :=
  layerMean w F k / countWeight w k

theorem layer_test (w : Finset (Point n) → ℝ) (F : FiniteMeasure EdgeSpace → ℝ) (k : ℕ) :
    layerMean w F k = evaluate w (iso (triples n)) (sectionTest (edgeAtom ∘ markPoint) F k) := by
  simp only [layerMean,sum_filter,evaluate,sectionTest,mul_ite,mul_zero,isolateMeasure,
    Function.comp_apply]

variable (hd : ∀ᶠ n in atTop, 0 ≤ d n)
    (hv : Tendsto (fun n => windowCoord n (d n)) atTop (𝓝 v))
include hd hv

theorem both_counts (k : ℕ) :
    Tendsto (fun n => countWeight (n := n) (bernWeight univ (d n/n)) k) atTop
      (𝓝 (poissonMass (criticalMass v) k)) ∧
    Tendsto (fun n => countWeight (fixedWeight (Point n) (sample d n)) k) atTop
      (𝓝 (poissonMass (criticalMass v) k)) := by
  have h := joint_regions hd hv (fun n (_ : Unit) => (univ : Finset (Point n)))
    (fun _ => criticalMass v) (Eventually.of_forall fun _ _ _ h => (h (Subsingleton.elim ..)).elim)
    (fun _ => critical_mean hd hv) (fun _ => k)
  simpa only [joint_region_formula,univ_inter,forall_const,countWeight,Fintype.prod_unique] using h

theorem unit_layer_limit {f : FiniteMeasure EdgeSpace → ℝ} (hf : ∀ a, |f a| ≤ 1)
    (hc : Continuous f) (k : ℕ) :
    Tendsto (fun n => layerMean (n := n) (bernWeight univ (d n/n)) f k) atTop
      (𝓝 (poissonLayer (criticalMass v) (intensity v) edgeAtom f k 0)) ∧
    Tendsto (fun n => layerMean (fixedWeight (Point n) (sample d n)) f k) atTop
      (𝓝 (poissonLayer (criticalMass v) (intensity v) edgeAtom f k 0)) := by
  letI : ContinuousAdd (FiniteMeasure EdgeSpace) := weak_add
  have hi := grid_layer hd hv edgeAtom_continuous hf hc k (tendsto_const_nhds (x := 0))
  let g (n : ℕ) := sectionTest (α := Point n) (edgeAtom ∘ markPoint) f k
  have hg : ∀ n S, |g n S| ≤ 1 := fun _ => section_le hf _ _
  have hb := (independent_test_limit (half_pos critical_pos) (window_compact hd hv)
    (critical_mean hd hv) g hg).add hi
  simp only [janossy,gridMarginal,g,zero_add,sub_add_cancel] at hb
  simp only [layer_test]
  refine ⟨hb,?_⟩
  simpa only [g,sub_add_cancel,zero_add] using (transfer_test hd hv g hg).add hb

theorem conditional_process (F : FiniteMeasure EdgeSpace →ᵇ ℝ) (k : ℕ) :
    (∀ᶠ n in atTop, 0 < countWeight (n := n) (bernWeight univ (d n/n)) k ∧
      0 < countWeight (fixedWeight (Point n) (sample d n)) k) ∧
    Tendsto (fun n => conditionalMean (n := n) (bernWeight univ (d n/n)) F k) atTop
      (𝓝 (iidLayer F k 0)) ∧
    Tendsto (fun n => conditionalMean (fixedWeight (Point n) (sample d n)) F k) atTop
      (𝓝 (iidLayer F k 0)) := by
  obtain ⟨hb,hu⟩ := both_counts hd hv k
  have hp := count_positive v k
  refine ⟨(hb.eventually_const_lt hp).and (hu.eventually_const_lt hp),?_⟩
  letI : ContinuousAdd (FiniteMeasure EdgeSpace) := weak_add
  let r := ‖F‖+1
  let g (a : FiniteMeasure EdgeSpace) := F a / r
  have hr : 0 < r := by unfold r; positivity
  have hg (a : FiniteMeasure EdgeSpace) : |g a| ≤ 1 := by
    unfold g
    rw [abs_div,abs_of_pos hr,div_le_iff₀ hr,one_mul,← Real.norm_eq_abs]
    exact (F.norm_coe_le_norm _).trans (le_add_of_nonneg_right zero_le_one)
  have hc : Continuous g := F.continuous.div_const _
  have he : (F : FiniteMeasure EdgeSpace → ℝ) = fun a => r * g a :=
    funext fun a => (mul_div_cancel₀ (F a) hr.ne').symm
  have hs (n : ℕ) (w : Finset (Point n) → ℝ) : layerMean w F k = r * layerMean w g k := by
    rw [he,layerMean,layerMean,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have hl : (r * poissonLayer (criticalMass v) (intensity v) edgeAtom g k 0) /
      poissonMass (criticalMass v) k = iidLayer F k 0 := by
    rw [← grid_scale hd hv edgeAtom_continuous hg hc,← he,(iid_identification hd hv F k 0).1,
      mul_div_cancel_left₀ _ hp.ne']
  obtain ⟨hb',hu'⟩ := unit_layer_limit hd hv hg hc k
  simp only [conditionalMean,hs,← hl]
  exact ⟨(hb'.const_mul r).div hb hp.ne',(hu'.const_mul r).div hu hp.ne'⟩

end
end Conditioning.Square
