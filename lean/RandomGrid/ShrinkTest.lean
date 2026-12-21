import RandomGrid.PrimalMinimum

/-! Affine contraction of the square, with the induced transformation
of nonnegative Lipschitz tests. -/
namespace RandomGrid.Directions
open Real MeasureTheory Filter
noncomputable section

variable {r : ℝ}

theorem blend_range (hr : r ∈ Set.Ioc (0:ℝ) 1) {x y : ℝ}
    (hx : x ∈ Set.Icc (-1:ℝ) 1) (hy : y ∈ Set.Icc (-1:ℝ) 1) :
    r*x+(1-r)*y ∈ Set.Icc (-1:ℝ) 1 := by
  have hp := hr.1.le
  have hq := sub_nonneg.mpr hr.2
  constructor
  · linarith [mul_le_mul_of_nonneg_left hx.1 hp,mul_le_mul_of_nonneg_left hy.1 hq]
  · linarith [mul_le_mul_of_nonneg_left hx.2 hp,mul_le_mul_of_nonneg_left hy.2 hq]

def blend (hr : r ∈ Set.Ioc (0:ℝ) 1) (z x : Box) : Box :=
  ⟨(r*x.val.1+(1-r)*z.val.1,r*x.val.2+(1-r)*z.val.2),
    blend_range hr x.property.1 z.property.1,blend_range hr x.property.2 z.property.2⟩

theorem blend_continuous (hr : r ∈ Set.Ioc (0:ℝ) 1) :
    Continuous (fun p : Box × Box => blend hr p.1 p.2) := by
  unfold blend
  fun_prop

theorem ray_blend (hr : r ∈ Set.Ioc (0:ℝ) 1) (z x : Box) (l : Label) (y : ℝ) :
    ray l (blend hr z x) y = r*ray l x y+(1-r)*ray l z y := by
  unfold blend ray form
  simp only
  ring

def shrinkTest (r : ℝ) (z : Box) (T : Test) : Test :=
  fun l y t => r * T l y (r*t+(1-r)*ray l z y)

variable {B K : ℝ} {T : Test}

theorem Admissible.shrink (ht : Admissible T B K) (hr : r ∈ Set.Ioc (0:ℝ) 1) (z : Box) :
    Admissible (shrinkTest r z T) (r*B) (r*K*3) := by
  have hp := hr.1
  have hq := sub_nonneg.mpr hr.2
  have hk := ht.lip
  have hb := ht.bound
  refine ⟨by positivity,by positivity,?_,?_⟩
  · intro l y hy t ht'
    obtain ⟨h₁,h₂⟩ := ht.range l y hy _ (blend_range hr ht' (ray_mem z.property l hy))
    exact ⟨mul_nonneg hp.le h₁,mul_le_mul_of_nonneg_left h₂ hp.le⟩
  · intro l y hy t ht' u hu v hv
    have hf := ht.diff l y hy _ (blend_range hr ht' (ray_mem z.property l hy))
      u hu _ (blend_range hr hv (ray_mem z.property l hu))
    have hd := (ray_regular z.property l).diff y hy u hu
    have he : |r*t+(1-r)*ray l z y-(r*v+(1-r)*ray l z u)| ≤ |t-v| + 2*|y-u| := by
      rw [show r*t+(1-r)*ray l z y-(r*v+(1-r)*ray l z u) =
        r*(t-v)+(1-r)*(ray l z y-ray l z u) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_pos hp,abs_of_nonneg hq]
      exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) hr.2)
        ((mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans hd)
    rw [shrinkTest,shrinkTest,← mul_sub,abs_mul,abs_of_pos hp]
    refine (mul_le_mul_of_nonneg_left hf hp.le).trans ?_
    rw [← mul_assoc,mul_assoc (r*K)]
    exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (t-v)]) (by positivity)

theorem potential_shrink (T : Test) (hr : r ∈ Set.Ioc (0:ℝ) 1) (z x : Box) :
    potential (shrinkTest r z T) x = r^2 * potential T (blend hr z x) := by
  have he (l : Label) : integral (traceSq (shrinkTest r z T) x l) =
      r^2 * integral (traceSq T (blend hr z x) l) := by
    simp only [integral,traceSq,shrinkTest,ray_blend,mul_pow,intervalIntegral.integral_const_mul]
  unfold potential average
  simp_rw [he]
  rw [← Finset.mul_sum]
  ring

end
end RandomGrid.Directions
