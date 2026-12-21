import RandomGrid.Strand
import RandomGrid.SliceRegular

/-! A residue class quadrature with a uniform additive error. -/
namespace RandomGrid.Directions
open Real Finset MeasureTheory
noncomputable section

variable {n h r : ℕ} {B K : ℝ} {g : ℝ → ℝ}

theorem strand_quadrature (hr : r < h) (hh : h ≤ n)
    (hg : ContinuousOn g (Set.Icc (-1:ℝ) 1)) (hk : 0 ≤ K)
    (hb : ∀ x ∈ Set.Icc (-1:ℝ) 1, |g x| ≤ B)
    (hl : ∀ x ∈ Set.Icc (-1:ℝ) 1, ∀ y ∈ Set.Icc (-1:ℝ) 1, |g x-g y| ≤ K*|x-y|) :
    |(∑ i ∈ range (strand n h r), g (strandNode n h r i)) -
      ((n:ℝ)/h)*((∫ z in (-1:ℝ)..1, g z)/2)| ≤ 6*K+B := by
  let N := strand n h r
  have hp : 0 < N := Nat.succ_pos _
  let M := (∫ z in (-1:ℝ)..1, g z)/2
  have hq := quadrature hg hk hl hp (leftEnd N) (fun i _ =>
    ⟨le_rfl,left_mono hp (Nat.lt_succ_self i)⟩)
  have ha : |(∑ i ∈ range N, g (strandNode n h r i)) -
      ∑ i ∈ range N, g (leftEnd N i)| ≤ 4*K := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
      (g := fun _ => K*(4/(N:ℝ))) ?_).trans ?_)
    · intro i hi
      have h := mem_range.mp hi
      have hx := cell_interval hp h (Set.left_mem_uIcc)
      exact (hl _ (strand_range hr hh h) _ hx).trans
        (mul_le_mul_of_nonneg_left (strand_near hr hh h) hk)
    · rw [sum_const,card_range,nsmul_eq_mul]
      apply le_of_eq
      field_simp
      ring
  have hc : |(N:ℝ)*M - ((n:ℝ)/h)*M| ≤ B := by
    rw [← sub_mul,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (strand_length hr hh)).trans (mean_bound hb)
  have he := (abs_sub_le _ (∑ i ∈ range N, g (leftEnd N i)) ((n:ℝ)/h*M)).trans
    (add_le_add ha ((abs_sub_le _ ((N:ℝ)*M) _).trans (add_le_add hq hc)))
  exact he.trans (by linarith)

variable {μ : Measure Box} {f : Plane → ℝ}

theorem Interior.strand_sum (hf : Interior μ f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n h r : ℕ), r < h → h ≤ n →
      ∀ (l : Label) (y : ℝ), y ∈ Set.Icc (0:ℝ) (1/2) →
      ∀ z ∈ Set.Icc (-1:ℝ) 1,
      |(∑ i ∈ range (strand n h r), slice f l y z (strandNode n h r i)) -
        ((n:ℝ)/h)*profile f l y z| ≤ C := by
  obtain ⟨K,hK⟩ := hf.slice_lipschitz
  obtain ⟨B,hB⟩ := hf.compact.exists_bound_of_continuous hf.smooth.continuous
  have hb := (norm_nonneg _).trans (hB 0)
  refine ⟨6*(K:ℝ)+8*B,by positivity,?_⟩
  intro n h r hr hh l y hy z hz
  have hc : Continuous (slice f l y z) :=
    (hf.slice_continuous l y).comp (continuous_const.prodMk continuous_id)
  refine strand_quadrature hr hh hc.continuousOn K.property ?_ ?_
  · intro w _
    rw [abs_of_nonneg (hf.slice_nn l hy z w),slice,div_le_iff₀ (by linarith [hy.2])]
    have ht := hB (sectionPoint l y z w)
    rw [norm_eq_abs,abs_of_nonneg (hf.nonneg _)] at ht
    nlinarith [hy.2]
  · intro w hw v hv
    have hd := (hK l).dist_le_mul (x := (y,z,w)) (y := (y,z,v)) ⟨hy,hz,hw⟩ ⟨hy,hz,hv⟩
    simpa only [integrand,Prod.dist_eq,dist_self,max_eq_right (abs_nonneg (w-v)),Real.dist_eq] using hd

end
end RandomGrid.Directions
