import RandomGrid.GridLimit
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! Compactness for positive linear functionals on the square.
Take a diagonal subsequence on a countable dense set, then use
uniform boundedness and the representation of positive states. -/
namespace RandomGrid.Directions
open Filter Topology Real MeasureTheory
noncomputable section

theorem bounded_actions (L : C(Box,ℝ) →ₗ[ℝ] ℝ) (hp : ∀ f, 0 ≤ f → 0 ≤ L f)
    {B : ℝ} (hb : L 1 ≤ B) (f : C(Box,ℝ)) : |L f| ≤ B*‖f‖ := by
  have h (x : Box) := abs_le.mp (show |f x| ≤ ‖f‖ by
    simpa using f.norm_coe_le_norm x)
  have ha := hp (‖f‖ • 1 - f) (fun x => by simpa using sub_nonneg.mpr (h x).2)
  have hc := hp (‖f‖ • 1 + f) (fun x => by
    change 0 ≤ ‖f‖ * (1:ℝ) + f x
    linarith [(h x).1])
  rw [map_sub,map_smul,smul_eq_mul] at ha
  rw [map_add,map_smul,smul_eq_mul] at hc
  rw [abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_left hb (norm_nonneg f)]

theorem subsequence_actions (L : ℕ → C(Box,ℝ) →ₗ[ℝ] ℝ)
    (hp : ∀ i f, 0 ≤ f → 0 ≤ L i f) {B : ℝ} (hb : ∀ i, L i 1 ≤ B) (hB : 0 < B) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ f, ∃ a, Tendsto (fun i => L (ψ i) f) atTop (𝓝 a) := by
  obtain ⟨f,hf⟩ := TopologicalSpace.exists_dense_seq C(Box,ℝ)
  let S := fun j : ℕ => Set.Icc (-(B*‖f j‖)) (B*‖f j‖)
  have hc : IsCompact {z : ℕ → ℝ | ∀ j, z j ∈ S j} :=
    isCompact_pi_infinite (s := S) fun _ => isCompact_Icc
  obtain ⟨z,_,ψ,hψ,ht⟩ := hc.tendsto_subseq (x := fun i j => L i (f j))
    (fun i j => abs_le.mp (bounded_actions _ (hp i) (hb i) (f j)))
  refine ⟨ψ,hψ,fun g => cauchySeq_tendsto_of_complete ?_⟩
  rw [Metric.cauchySeq_iff]
  intro ε he
  obtain ⟨j,hj⟩ := Metric.denseRange_iff.mp hf g (ε/3/B) (by positivity)
  have hu (i : ℕ) : dist (L (ψ i) g) (L (ψ i) (f j)) < ε/3 := by
    rw [Real.dist_eq,← map_sub]
    rw [dist_eq_norm,lt_div_iff₀ hB] at hj
    exact (bounded_actions _ (hp _) (hb _) _).trans_lt (by rwa [mul_comm])
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ((tendsto_pi_nhds.mp ht j).cauchySeq)
    (ε/3) (by positivity)
  refine ⟨N,?_⟩
  intro i hi k hk
  have hh : dist (L (ψ i) (f j)) (L (ψ k) (f j)) < ε/3 := hN i hi k hk
  refine (dist_triangle _ (L (ψ i) (f j)) _).trans_lt ?_
  have hv := dist_triangle (L (ψ i) (f j)) (L (ψ k) (f j)) (L (ψ k) g)
  rw [dist_comm (L (ψ k) (f j))] at hv
  linarith [hu i,hu k]

theorem compact_actions (L : ℕ → C(Box,ℝ) →ₗ[ℝ] ℝ)
    (hp : ∀ i f, 0 ≤ f → 0 ≤ L i f) {a : ℝ} (ha : 0 < a)
    (ht : Tendsto (fun i => L i 1) atTop (𝓝 a)) :
    ∃ (ψ : ℕ → ℕ) (ν : Measure Box), StrictMono ψ ∧ IsFiniteMeasure ν ∧
      ∀ f : C(Box,ℝ), Tendsto (fun i => L (ψ i) f) atTop (𝓝 (∫ x, f x ∂ν)) := by
  obtain ⟨B,hb⟩ := ht.bddAbove_range
  obtain ⟨ψ,hψ,hu⟩ := subsequence_actions L hp
    (fun i => (hb (Set.mem_range_self i)).trans (le_max_left B 1)) (lt_max_of_lt_right zero_lt_one)
  choose v hv using hu
  let M : C(Box,ℝ) →ₗ[ℝ] ℝ := {
    toFun := v
    map_add' := fun f g => tendsto_nhds_unique (hv (f+g))
      (by simpa only [map_add] using (hv f).add (hv g))
    map_smul' := fun r f => tendsto_nhds_unique (hv (r • f))
      (by simpa only [map_smul,smul_eq_mul,RingHom.id_apply] using (hv f).const_mul r) }
  have hm : M 1 = a := tendsto_nhds_unique (hv 1) (ht.comp hψ.tendsto_atTop)
  have hy : ∀ f, 0 ≤ f → 0 ≤ M f :=
    fun f h => ge_of_tendsto (hv f) (Eventually.of_forall fun i => hp _ _ h)
  obtain ⟨μ,hμ,he⟩ := Envelope.state_measure (a⁻¹ • M)
    (by simp [hm,ha.ne']) (fun f h => mul_nonneg (inv_nonneg.mpr ha.le) (hy f h))
  refine ⟨ψ,Real.toNNReal a • μ,hψ,inferInstance,?_⟩
  intro f
  rw [integral_smul_nnreal_measure,he,NNReal.smul_def,Real.coe_toNNReal _ ha.le,
    smul_eq_mul,LinearMap.smul_apply,smul_eq_mul,mul_inv_cancel_left₀ ha.ne']
  exact hv f

end
end RandomGrid.Directions
