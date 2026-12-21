import RandomGrid.Interior
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Coordinates on a projected line. The independent coordinate is the
one with smaller absolute coefficient, including at the two end angles. -/
namespace RandomGrid.Directions
open Real MeasureTheory Set
noncomputable section

def free (l : Label) (p : Plane) : ℝ := if l.1 then p.1 else p.2

def slope (l : Label) (y : ℝ) := if l.1 && l.2 then -(1-y) else 1-y

def shift (l : Label) (y w : ℝ) := if !l.1 && l.2 then -(y*w) else y*w

def place (l : Label) (t w : ℝ) : Plane := if l.1 then (w,t) else (t,w)

def sectionPoint (l : Label) (y z w : ℝ) : Plane :=
  place l ((z-shift l y w)/slope l y) w

def slice (f : Plane → ℝ) (l : Label) (y z w : ℝ) : ℝ :=
  4*f (sectionPoint l y z w)/(1-y)

def profile (f : Plane → ℝ) : Test := fun l y z =>
  (∫ w in (-1:ℝ)..1, slice f l y z w)/2

variable {y : ℝ} (l : Label)

theorem slope_abs (hy : y ∈ Icc (0:ℝ) (1/2)) :
    |slope l y| = 1-y := by
  unfold slope
  split <;> simp only [abs_neg,abs_of_pos (by linarith [hy.2] : 0 < 1-y)]

theorem slope_ne (hy : y ∈ Icc (0:ℝ) (1/2)) : slope l y ≠ 0 := by
  rw [← abs_pos,slope_abs l hy]
  linarith [hy.2]

theorem ray_place (y t w : ℝ) : ray l (place l t w) y = slope l y*t+shift l y w := by
  rcases l with ⟨s,m⟩
  cases s <;> cases m <;> simp [ray,place,form,slope,shift] <;> ring

@[simp] theorem free_section (y z w : ℝ) : free l (sectionPoint l y z w) = w := by
  unfold free sectionPoint place
  split <;> rfl

theorem ray_section (hy : y ∈ Icc (0:ℝ) (1/2)) (z w : ℝ) :
    ray l (sectionPoint l y z w) y = z := by
  rw [sectionPoint,ray_place,mul_div_cancel₀ _ (slope_ne l hy),sub_add_cancel]

theorem section_ray (hy : y ∈ Icc (0:ℝ) (1/2)) (x : Plane) :
    sectionPoint l y (ray l x y) (free l x) = x := by
  have h : ∀ t w, sectionPoint l y (ray l (place l t w) y) w = place l t w := by
    intro t w
    rw [sectionPoint,ray_place,add_sub_cancel_right, mul_div_cancel_left₀ _ (slope_ne l hy)]
  by_cases hl : l.1 = true
  · simpa [place,free,hl] using h x.2 x.1
  · simpa [place,free,hl] using h x.1 x.2

variable {μ : Measure Box} {f : Plane → ℝ}

theorem Interior.mem_square (hf : Interior μ f) {x : Plane} (h : f x ≠ 0) :
    x ∈ square := by
  have hx := hf.inside (subset_tsupport f h)
  rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff,norm_eq_abs,norm_eq_abs] at hx
  exact ⟨abs_le.mp hx.1.le,abs_le.mp hx.2.le⟩

theorem Interior.slice_support (hf : Interior μ f) (hy : y ∈ Icc (0:ℝ) (1/2))
    {z w : ℝ} (h : f (sectionPoint l y z w) ≠ 0) :
    (z,w) ∈ square := by
  have hx := hf.mem_square h
  have hz := ray_mem hx l hy
  rw [ray_section l hy] at hz
  refine ⟨hz,?_⟩
  have hw : free l (sectionPoint l y z w) ∈ Icc (-1:ℝ) 1 := by
    unfold free
    split
    · exact hx.1
    · exact hx.2
  rwa [free_section] at hw

theorem Interior.slice_nn (hf : Interior μ f) (hy : y ∈ Icc (0:ℝ) (1/2))
    (z w : ℝ) : 0 ≤ slice f l y z w :=
  div_nonneg (mul_nonneg (by norm_num) (hf.nonneg _)) (by linarith [hy.2])

theorem Interior.slice_continuous (hf : Interior μ f) (y : ℝ) :
    Continuous (fun p : Plane => slice f l y p.1 p.2) := by
  have hc := hf.smooth.continuous
  rcases l with ⟨s,m⟩
  cases s <;> cases m <;> simp only [slice,sectionPoint,place,shift,Bool.false_eq_true,
    if_false,if_true,Bool.not_false,Bool.not_true,Bool.true_and,Bool.false_and] <;> fun_prop

end
end RandomGrid.Directions
