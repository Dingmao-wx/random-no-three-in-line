import RandomGrid.MixIntegral

/-! Continuity of test payoffs on the compact square. -/
namespace RandomGrid.Directions
open Real Finset MeasureTheory
noncomputable section

abbrev Box := ↥square

instance boxCompact : CompactSpace Box :=
  isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)

instance boxNonempty : Nonempty Box := ⟨⟨(0,0),by exact ⟨⟨by norm_num,by norm_num⟩,⟨by norm_num,by norm_num⟩⟩⟩⟩

theorem ray_dist (l : Label) (x w : Box) {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) (1/2)) :
    |ray l x y-ray l w y| ≤ dist x w := by
  have h₁ : |x.val.1-w.val.1| ≤ dist x w := by
    rw [Subtype.dist_eq,Prod.dist_eq,Real.dist_eq]; exact le_max_left _ _
  have h₂ : |x.val.2-w.val.2| ≤ dist x w := by
    rw [Subtype.dist_eq,Prod.dist_eq,Real.dist_eq,Real.dist_eq]; exact le_max_right _ _
  have h (a b : ℝ) (ha : |a| ≤ dist x w) (hb : |b| ≤ dist x w) :
      |(1-y)*a+y*b| ≤ dist x w := by
    have hp : 0 ≤ 1-y := by linarith [hy.2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hp,abs_of_nonneg hy.1]
    linarith only [mul_le_mul_of_nonneg_left ha hp,mul_le_mul_of_nonneg_left hb hy.1]
  have h₃ : |-(x.val.2-w.val.2)| ≤ dist x w := by rwa [abs_neg]
  rcases l with ⟨s,m⟩
  cases s <;> cases m <;> simp only [ray,form,Bool.false_eq_true,if_true,if_false]
  · convert h _ _ h₁ h₂ using 2; ring
  · convert h _ _ h₁ h₃ using 2; ring
  · convert h _ _ h₂ h₁ using 2; ring
  · convert h _ _ h₃ h₁ using 2; ring

variable {B K : ℝ} {T : Test}

theorem Admissible.trace_dist (ht : Admissible T B K) (l : Label) (x w : Box)
    {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) (1/2)) :
    |traceSq T x l y - traceSq T w l y| ≤ (2*B*K)*dist x w := by
  have h₁ := ray_mem x.property l hy
  have h₂ := ray_mem w.property l hy
  obtain ⟨hx,hx'⟩ := ht.range l _ hy _ h₁
  obtain ⟨hw,hw'⟩ := ht.range l _ hy _ h₂
  have he := ht.diff l _ hy _ h₁ _ hy _ h₂
  rw [sub_self,abs_zero,zero_add] at he
  have hh := he.trans (mul_le_mul_of_nonneg_left (ray_dist l x w hy) ht.lip)
  rw [traceSq,traceSq,sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg hx hw),mul_assoc (2*B)]
  exact mul_le_mul (by linarith) hh (abs_nonneg _) (by have := ht.bound; positivity)

theorem Admissible.continuous_trace (ht : Admissible T B K) (l : Label) :
    Continuous (fun x : Box => integral (traceSq T x l)) := by
  have hb := ht.bound
  have hk := ht.lip
  apply LipschitzWith.continuous (K := ⟨B*K,by positivity⟩)
  apply LipschitzWith.of_dist_le_mul
  intro x w
  change dist (integral (traceSq T x l)) (integral (traceSq T w l)) ≤ B*K*dist x w
  rw [Real.dist_eq,integral,integral,← intervalIntegral.integral_sub
    (ht.trace x.property l).integrable (ht.trace w.property l).integrable,← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2*B*K*dist x w) ?_).trans ?_
  · intro y hy
    rw [Set.uIoc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at hy
    rw [Real.norm_eq_abs]
    exact ht.trace_dist l x w ⟨hy.1.le,hy.2⟩
  · rw [sub_zero,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    exact le_of_eq (by ring)

theorem Admissible.continuous_potential (ht : Admissible T B K) :
    Continuous (fun x : Box => potential T x) := by
  unfold potential average
  exact continuous_const.mul ((continuous_finset_sum _ (fun l _ => ht.continuous_trace l)).div_const _)

end
end RandomGrid.Directions
