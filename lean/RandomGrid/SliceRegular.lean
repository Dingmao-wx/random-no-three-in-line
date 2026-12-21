import RandomGrid.Slice

/-! A common Lipschitz bound in angle, projection and free coordinate. -/
namespace RandomGrid.Directions
open Real MeasureTheory Set
noncomputable section

def prism : Set (ℝ × Plane) := Icc (0:ℝ) (1/2) ×ˢ square

def integrand (f : Plane → ℝ) (l : Label) (p : ℝ × Plane) :=
  slice f l p.1 p.2.1 p.2.2

variable {μ : Measure Box} {f : Plane → ℝ}

theorem Interior.integrand_smooth (hf : Interior μ f) (l : Label) {p : ℝ × Plane}
    (hp : p ∈ prism) : ContDiffAt ℝ 1 (integrand f l) p := by
  have hs : ContDiff ℝ 1 f := hf.smooth.of_le (by simp)
  have hn : 1-p.1 ≠ 0 := by linarith [hp.1.2]
  have hn' : p.1-1 ≠ 0 := by linarith [hp.1.2]
  have hy : ContDiffAt ℝ 1 (fun x : ℝ × Plane => x.1) p := contDiff_fst.contDiffAt
  have hz : ContDiffAt ℝ 1 (fun x : ℝ × Plane => x.2.1) p :=
    (contDiff_fst.comp contDiff_snd).contDiffAt
  have hw : ContDiffAt ℝ 1 (fun x : ℝ × Plane => x.2.2) p :=
    (contDiff_snd.comp contDiff_snd).contDiffAt
  have h1 : ContDiffAt ℝ 1 (fun _ : ℝ × Plane => (1:ℝ)) p := contDiffAt_const
  have h4 : ContDiffAt ℝ 1 (fun _ : ℝ × Plane => (4:ℝ)) p := contDiffAt_const
  have hd := h1.sub hy
  have hm := hz.sub (hy.mul hw)
  rcases l with ⟨s,m⟩
  cases s <;> cases m <;> unfold integrand <;>
    simp [slice,sectionPoint,place,slope,shift]
  · exact (h4.mul (hs.contDiffAt.comp p ((hm.div hd hn).prodMk hw))).div hd hn
  · exact (h4.mul (hs.contDiffAt.comp p (((hz.add (hy.mul hw)).div hd hn).prodMk hw))).div hd hn
  · exact (h4.mul (hs.contDiffAt.comp p (hw.prodMk (hm.div hd hn)))).div hd hn
  · exact (h4.mul (hs.contDiffAt.comp p (hw.prodMk (hm.div (hy.sub h1) hn')))).div hd hn

theorem Interior.slice_lipschitz (hf : Interior μ f) :
    ∃ K : NNReal, ∀ l, LipschitzOnWith K (integrand f l) prism := by
  have hc : IsCompact prism := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hv : Convex ℝ prism := (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))
  have he : ∀ l, ∃ K : NNReal, LipschitzOnWith K (integrand f l) prism := by
    intro l
    have hd : ContinuousOn (fderiv ℝ (integrand f l)) prism := fun p hp =>
      ((hf.integrand_smooth l hp).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
    obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hd
    refine ⟨⟨max C 0,le_max_right _ _⟩,hv.lipschitzOnWith_of_nnnorm_fderiv_le
      (𝕜 := ℝ) (fun p hp => (hf.integrand_smooth l hp).differentiableAt le_rfl) ?_⟩
    intro p hp
    exact (hC p hp).trans (le_max_left _ _)
  choose K hK using he
  refine ⟨Finset.univ.sup K,fun l => LipschitzOnWith.of_dist_le_mul ?_⟩
  intro p hp q hq
  exact ((hK l).dist_le_mul p hp q hq).trans
    (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (Finset.le_sup (Finset.mem_univ l))) dist_nonneg)

theorem Interior.slice_interval (hf : Interior μ f) (l : Label) (y z : ℝ) :
    IntervalIntegrable (slice f l y z) volume (-1) 1 :=
  ((hf.slice_continuous l y).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _

theorem Interior.profile_regular (hf : Interior μ f) :
    ∃ B K, Admissible (profile f) B K := by
  obtain ⟨C,hC⟩ := hf.compact.exists_bound_of_continuous hf.smooth.continuous
  obtain ⟨K,hK⟩ := hf.slice_lipschitz
  have hc := (norm_nonneg _).trans (hC 0)
  refine ⟨8*C,K,by positivity,K.property,?_,?_⟩
  · intro l y hy z _
    have h : 0 ≤ profile f l y z := div_nonneg
      (intervalIntegral.integral_nonneg (by norm_num) (fun w _ => hf.slice_nn l hy z w)) (by norm_num)
    refine ⟨h,(le_abs_self _).trans (mean_bound ?_)⟩
    intro w _
    rw [abs_of_nonneg (hf.slice_nn l hy z w),slice,div_le_iff₀ (by linarith [hy.2])]
    have ht := hC (sectionPoint l y z w)
    rw [norm_eq_abs,abs_of_nonneg (hf.nonneg _)] at ht
    nlinarith [hy.2]
  · intro l y hy z hz u hu v hv
    rw [profile,profile,← sub_div,← intervalIntegral.integral_sub (hf.slice_interval l y z)
      (hf.slice_interval l u v)]
    apply mean_bound
    intro w hw
    have hh := (hK l).dist_le_mul (x := (y,z,w)) (y := (u,v,w)) ⟨hy,hz,hw⟩ ⟨hu,hv,hw⟩
    rw [Real.dist_eq,Prod.dist_eq,Prod.dist_eq,dist_self,max_eq_left (dist_nonneg),
      Real.dist_eq,Real.dist_eq] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (max_le (le_add_of_nonneg_right (abs_nonneg _))
      (le_add_of_nonneg_left (abs_nonneg _))) K.property)

end
end RandomGrid.Directions
