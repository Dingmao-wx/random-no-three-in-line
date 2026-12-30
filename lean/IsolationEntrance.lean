import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! One-sided covariance control on a finite product of Bernoulli spaces.
The list gives the success probabilities of the successive bits.
No monotonicity assumption is made on the functions of the bits. -/
namespace IsolationEntrance
noncomputable section

abbrev Rate := Set.Icc (0 : ℝ) 1
abbrev Obs := List Bool → ℝ

def branch (f : Obs) (b : Bool) : Obs := fun s => f (b :: s)

def avg : List Rate → Obs → ℝ
  | [], f => f []
  | p :: ps, f => (1-p.val)*avg ps (branch f false) + p.val*avg ps (branch f true)

def delta (f : Obs) : Obs := fun s => f (true :: s) - f (false :: s)
def sqp (a : ℝ) : ℝ := max a 0 ^ 2

def energy : List Rate → Obs → ℝ
  | [], _ => 0
  | p :: ps, f =>
    (1-p.val)*energy ps (branch f false) + p.val*energy ps (branch f true) +
    p.val*(1-p.val)*avg ps (fun s => sqp (delta f s))

def cov (ps : List Rate) (f g : Obs) :=
  avg ps (fun s => f s * g s) - avg ps f * avg ps g

theorem avg_mono (ps : List Rate) (f g : Obs) (h : ∀ s, f s ≤ g s) :
    avg ps f ≤ avg ps g := by
  induction ps generalizing f g with
  | nil => exact h []
  | cons p ps ih =>
    simp only [avg]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (ih _ _ (fun s => h (false :: s))) (sub_nonneg.mpr p.2.2))
      (mul_le_mul_of_nonneg_left (ih _ _ (fun s => h (true :: s))) p.2.1)

theorem avg_affine (ps : List Rate) (f : Obs) (a b : ℝ) :
    avg ps (fun s => a * f s + b) = a * avg ps f + b := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih =>
    have he (u : Bool) : avg ps (branch (fun s => a*f s+b) u) =
        a*avg ps (branch f u)+b := ih (branch f u)
    simp only [avg, he]
    ring

theorem avg_delta (ps : List Rate) (f : Obs) :
    avg ps (delta f) = avg ps (branch f true) - avg ps (branch f false) := by
  suffices h : ∀ g k : Obs, avg ps (fun s => g s - k s) = avg ps g - avg ps k from
    h (branch f true) (branch f false)
  clear f
  induction ps with
  | nil => intros; rfl
  | cons p ps ih =>
    intro g k
    have he (u : Bool) : avg ps (branch (fun s => g s-k s) u) =
        avg ps (branch g u) - avg ps (branch k u) := ih _ _
    simp only [avg, he]
    ring

theorem tangent (a x : ℝ) (ha : 0 ≤ a) :
    2*a*x - a^2 ≤ sqp x := by
  unfold sqp
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx]
    nlinarith [sq_nonneg (x-a)]
  · rw [max_eq_right hx]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ha hx]

theorem jensen (ps : List Rate) (f : Obs) :
    sqp (avg ps f) ≤ avg ps (fun s => sqp (f s)) := by
  let a := max (avg ps f) 0
  have h := avg_mono ps (fun s => 2*a * f s + -(a^2)) (fun s => sqp (f s))
    (fun s => tangent a (f s) (le_max_right _ _))
  rw [avg_affine] at h
  unfold sqp at *
  dsimp [a] at h
  rcases le_total 0 (avg ps f) with hv | hv
  · rw [max_eq_left hv] at h ⊢
    linarith
  · rw [max_eq_right hv] at h ⊢
    linarith

theorem cov_step (p : Rate) (ps : List Rate) (f g : Obs) :
    cov (p :: ps) f g = (1-p.val)*cov ps (branch f false) (branch g false) +
      p.val*cov ps (branch f true) (branch g true) +
      p.val*(1-p.val)*(avg ps (delta f) * avg ps (delta g)) := by
  rw [avg_delta, avg_delta]
  have he (u : Bool) : branch (fun s => f s * g s) u =
      fun s => branch f u s * branch g u s := rfl
  simp only [cov, avg, he]
  ring

theorem scalar (x y t : ℝ) (ht : 0 ≤ t) :
    0 ≤ 2*t*(x*y) + t^2*(x*x+y*y) + sqp x + sqp y := by
  unfold sqp
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx]
    nlinarith only [sq_nonneg (x+t*y), sq_nonneg (t*x), sq_nonneg (max y 0)]
  rcases le_total 0 y with hy | hy
  · rw [max_eq_left hy]
    nlinarith only [sq_nonneg (y+t*x), sq_nonneg (t*y), sq_nonneg (max x 0)]
  have h := mul_nonneg ht (mul_nonneg_of_nonpos_of_nonpos hx hy)
  nlinarith only [h, sq_nonneg (t*x), sq_nonneg (t*y), sq_nonneg (max x 0), sq_nonneg (max y 0)]

def balance (ps : List Rate) (f g : Obs) (t : ℝ) :=
  2*t*cov ps f g + t^2*(cov ps f f + cov ps g g) + energy ps f + energy ps g

theorem innovation (ps : List Rate) (f g : Obs) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ 2*t*(avg ps (delta f)*avg ps (delta g)) +
          t^2*(avg ps (delta f)*avg ps (delta f) + avg ps (delta g)*avg ps (delta g)) +
          avg ps (fun s => sqp (delta f s)) + avg ps (fun s => sqp (delta g s)) := by
  linarith only [scalar (avg ps (delta f)) (avg ps (delta g)) t ht,
    jensen ps (delta f), jensen ps (delta g)]

theorem balance_nonneg (ps : List Rate) (f g : Obs) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ balance ps f g t := by
  induction ps generalizing f g with
  | nil =>
    simp only [balance, cov, avg, energy]
    simp
  | cons p ps ih =>
    have hn := sub_nonneg.mpr p.2.2
    have h := add_nonneg
      (add_nonneg
        (mul_nonneg hn (ih (branch f false) (branch g false)))
        (mul_nonneg p.2.1 (ih (branch f true) (branch g true))))
      (mul_nonneg (mul_nonneg p.2.1 hn) (innovation ps f g t ht))
    simp only [balance, cov_step, energy] at h ⊢
    linarith only [h]

theorem variance_bound (ps : List Rate) (f g : Obs) (V Q : ℝ)
    (hv : cov ps f f + cov ps g g + 2*cov ps f g ≤ V)
    (he : energy ps f + energy ps g ≤ Q) :
    cov ps f f + cov ps g g ≤ 2*V + 4*Q := by
  have h := balance_nonneg ps f g (1/2) (by norm_num)
  unfold balance at h
  linarith only [hv, he, h]

theorem avg_add (ps : List Rate) (f g : Obs) :
    avg ps (fun s => f s + g s) = avg ps f + avg ps g := by
  induction ps generalizing f g with
  | nil => rfl
  | cons p ps ih =>
    have he (u : Bool) : avg ps (branch (fun s => f s+g s) u) =
        avg ps (branch f u) + avg ps (branch g u) := ih _ _
    simp only [avg, he]
    ring

theorem var_sum (ps : List Rate) (f g : Obs) :
    cov ps (fun s => f s + g s) (fun s => f s + g s) =
    cov ps f f + cov ps g g + 2*cov ps f g := by
  have he : (fun s => (f s+g s)*(f s+g s)) =
      fun s => (f s*f s + g s*g s) + (f s*g s + f s*g s) := by
    funext s
    ring
  unfold cov
  rw [he]
  simp only [avg_add]
  ring

theorem clipped_point (x y a : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) :
    (min x a + min y a - a)^2 ≤ a*|x+y-a| := by
  have h : |min x a + min y a - a| ≤ a := by
    rw [abs_le]
    constructor
    · linarith [le_min hx ha, le_min hy ha]
    · linarith [min_le_right x a, min_le_right y a]
  have h' : |min x a + min y a - a| ≤ |x+y-a| := by
    rw [abs_le]
    constructor
    · rcases le_total x a with h₁ | h₁
      · rcases le_total y a with h₂ | h₂
        · rw [min_eq_left h₁, min_eq_left h₂]
          exact neg_abs_le _
        · rw [min_eq_right h₂]
          linarith [le_min hx ha, abs_nonneg (x+y-a)]
      · rw [min_eq_right h₁]
        linarith [le_min hy ha, abs_nonneg (x+y-a)]
    · linarith [min_le_left x a, min_le_left y a, le_abs_self (x+y-a)]
  rw [← sq_abs, pow_two]
  exact mul_le_mul h h' (abs_nonneg _) ha

theorem var_center (ps : List Rate) (f : Obs) (a : ℝ) :
    cov ps f f ≤ avg ps (fun s => (f s-a)^2) := by
  have he : (fun s => (f s-a)^2) =
      fun s => f s * f s + ((-2*a)*f s + a^2) := by
    funext s
    ring
  rw [he, avg_add, avg_affine, cov]
  nlinarith only [sq_nonneg (avg ps f-a)]

/-- Variance conclusion of Proposition 6.3 with a supplied upper bound on energy. -/
theorem clipped_variance (ps : List Rate) (x y : Obs) (a Q : ℝ)
    (hx : ∀ s, 0 ≤ x s) (hy : ∀ s, 0 ≤ y s) (ha : 0 ≤ a)
    (he : energy ps (fun s => min (x s) a) + energy ps (fun s => min (y s) a) ≤ Q) :
    let f : Obs := fun s => min (x s) a
    let g : Obs := fun s => min (y s) a
    cov ps f f + cov ps g g ≤ 2*(a * avg ps (fun s => |x s + y s - a|)) + 4*Q := by
  intro f g
  apply variance_bound ps f g _ _ _ he
  rw [← var_sum]
  apply le_trans (var_center ps _ a)
  have h := avg_affine ps (fun s => |x s + y s - a|) a 0
  rw [add_zero] at h
  rw [← h]
  exact avg_mono ps _ _ (fun s => by
    rw [add_zero]
    exact clipped_point _ _ a (hx s) (hy s) ha)

end
end IsolationEntrance
