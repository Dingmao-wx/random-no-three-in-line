import RandomGrid.TestField

/-! Mixing tests by averaging their squares preserves the Lipschitz
condition, makes the potential affine and decreases the cubic penalty. -/
namespace RandomGrid.Directions
open Real
noncomputable section
variable {a b x y u v t : ℝ}

def rms (a b x y : ℝ) := √(a*x^2+b*y^2)

theorem rms_sq (ha : 0 ≤ a) (hb : 0 ≤ b) (x y : ℝ) :
    rms a b x y ^ 2 = a*x^2+b*y^2 := sq_sqrt (by positivity)

theorem rms_mean (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b = 1) (x y : ℝ) :
    a*x+b*y ≤ rms a b x y := by
  apply le_of_sq_le_sq _ (show 0 ≤ rms a b x y from sqrt_nonneg _)
  rw [rms_sq ha hb]
  have hh : (a*x+b*y)^2 + a*b*(x-y)^2 = (a+b)*(a*x^2+b*y^2) := by ring
  rw [he,one_mul] at hh
  exact le_trans (le_add_of_nonneg_right (by positivity)) hh.le

theorem rms_shift (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b = 1) (ht : 0 ≤ t)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : x ≤ u+t) (hv : y ≤ v+t) :
    rms a b x y ≤ rms a b u v + t := by
  apply le_of_sq_le_sq _ (show 0 ≤ rms a b u v + t from add_nonneg (sqrt_nonneg _) ht)
  rw [rms_sq ha hb]
  refine (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hu 2) ha)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hv 2) hb)).trans ?_
  rw [add_sq (rms a b u v),rms_sq ha hb]
  linarith only [mul_le_mul_of_nonneg_right (rms_mean ha hb he u v) ht,
    congrArg (fun c => c*t^2) he]

theorem rms_bound (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b = 1)
    (hx : x ∈ Set.Icc 0 t) (hy : y ∈ Set.Icc 0 t) : rms a b x y ∈ Set.Icc 0 t := by
  refine ⟨sqrt_nonneg _,?_⟩
  have hh := rms_shift (u := 0) (v := 0) ha hb he (hx.1.trans hx.2) hx.1 hy.1
    (by simpa using hx.2) (by simpa using hy.2)
  simpa [rms] using hh

theorem cube_support (hx : 0 ≤ x) (ht : 0 ≤ t) : 3*t*x^2 - t^3 ≤ 2*x^3 := by
  linarith [mul_nonneg (sq_nonneg (x-t)) (show 0 ≤ 2*x+t by positivity)]

theorem rms_cube (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b = 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : rms a b x y ^ 3 ≤ a*x^3+b*y^3 := by
  let m := rms a b x y
  have hm : 0 ≤ m := sqrt_nonneg _
  have hs : m^2 = a*x^2+b*y^2 := rms_sq ha hb x y
  change m^3 ≤ _
  linarith only [mul_le_mul_of_nonneg_left (cube_support hx hm) ha,
    mul_le_mul_of_nonneg_left (cube_support hy hm) hb,congrArg (fun c => c*m^3) he,
    congrArg (fun c => c*m) hs]

def mix (a b : ℝ) (T U : Test) : Test := fun l y z => rms a b (T l y z) (U l y z)

theorem Admissible.mix_test {T U : Test} {B K C L : ℝ}
    (ht : Admissible T B K) (hu : Admissible U C L)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b = 1) :
    Admissible (mix a b T U) (max B C) (max K L) := by
  have hk : 0 ≤ max K L := ht.lip.trans (le_max_left _ _)
  refine ⟨le_max_of_le_left ht.bound,hk,?_,?_⟩
  · intro l y hy z hz
    have hf := ht.range l y hy z hz
    have hg := hu.range l y hy z hz
    exact rms_bound ha hb he ⟨hf.1,hf.2.trans (le_max_left _ _)⟩
      ⟨hg.1,hg.2.trans (le_max_right _ _)⟩
  · intro l y hy z hz r hr s hs
    have hf := (ht.diff l y hy z hz r hr s hs).trans
      (mul_le_mul_of_nonneg_right (le_max_left K L) (by positivity))
    have hg := (hu.diff l y hy z hz r hr s hs).trans
      (mul_le_mul_of_nonneg_right (le_max_right K L) (by positivity))
    have h₀ : 0 ≤ max K L * (|y-r|+|z-s|) := by positivity
    rw [mix,mix,abs_le]
    constructor
    · have hh := rms_shift (u := T l y z) (v := U l y z) ha hb he h₀
        (ht.range l r hr s hs).1 (hu.range l r hr s hs).1
        (by linarith [(abs_le.mp hf).1]) (by linarith [(abs_le.mp hg).1])
      linarith
    · have hh := rms_shift (u := T l r s) (v := U l r s) ha hb he h₀
        (ht.range l y hy z hz).1 (hu.range l y hy z hz).1
        (by linarith [(abs_le.mp hf).2]) (by linarith [(abs_le.mp hg).2])
      linarith

end
end RandomGrid.Directions
