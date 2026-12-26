import BoxCommutator
import PoissonEquation

/-! One-coordinate Poisson comparison without any smoothness of the original test. -/
namespace Conditioning.Bridges
open Finset Real
noncomputable section
variable {ι X : Type*}

open Stein
structure Coordinate (A : Action ι X) (i : ι) where
  N : X → ℕ
  set : X → ℕ → X
  slow : Slow A N
  read : ∀ x, set x (N x) = x
  inc : ∀ x, N (A.go i 1 x) = N x + 1
  keep : ∀ x, set (A.go i 1 x) = set x

variable {A : Action ι X} {P : (X → ℝ) →ₗ[ℝ] ℝ} {I : List ι} {z : ι}
  {a b c E : ℝ} {t r : ℕ}

variable {i : ι} (u : Coordinate A i) {μ : ℝ}

def replaceAt (μ : ℝ) (f : X → ℝ) (x : X) := mean μ (fun j => f (u.set x j))
def solveAt (μ : ℝ) (f : X → ℝ) (x : X) := solution μ (fun j => f (u.set x j)) (u.N x)

theorem solve_identity (hm : 0 < μ) (f : X → ℝ) :
    f - replaceAt u μ f =
    μ • move A i 1 (solveAt u μ f) - times u.N (solveAt u μ f) := by
  funext x
  simp only [move,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,times,solveAt,u.inc,u.keep,
    stein_equation hm,replaceAt,u.read]

def Normal (P : (X → ℝ) →ₗ[ℝ] ℝ) := ∀ g B, Bounded g B → |P g| ≤ B

def Equation (P : (X → ℝ) →ₗ[ℝ] ℝ) (J : List ι) (μ α β : ℝ) :=
  ∀ (g : X → ℝ) (H D : ℝ), 0 ≤ H → 0 ≤ D → Bounded g H →
    (∀ j ∈ J, Slope A j g D) → |μ*P (move A i 1 g) - P (times u.N g)| ≤ α*H + β*D

variable {α β : ℝ}

theorem direct (hm : 0 < μ) (he : Equation u P I μ α β)
    {f : X → ℝ} (hf : Bounded f 1) :
    |P f - P (replaceAt u μ f)| ≤ α*(6/√μ) + β*(2*(6/√μ)) := by
  have h : Bounded (solveAt u μ f) (6/√μ) := fun _ => solution_bound hm (fun _ => hf _) _
  rw [← map_sub,solve_identity u hm,map_sub,map_smul,smul_eq_mul]
  apply he _ _ _ (by positivity) (by positivity) h
  intro j _ x
  rw [two_mul]
  exact (abs_sub ..).trans (add_le_add (h _) (h _))

theorem smooth_equation (hP : Normal P) (hm : 0 < μ) (he : Equation u P I μ α β)
    (ht : 0 < t) {f : X → ℝ} (hf : Bounded f 1) :
    |P (blur A I t f) - P (blur A I t (replaceAt u μ f))| ≤
      α*(6/√μ) + β*(2*(6/√μ)/t) + I.length*(t*(6/√μ)) := by
  have h : Bounded (solveAt u μ f) (6/√μ) := fun _ => solution_bound hm (fun _ => hf _) _
  have h₁ := he _ _ (2*(6/√μ)/t) (by positivity : 0 ≤ 6/√μ) (by positivity)
    (blur_bound A I ht h) (blur_edge A I ht h)
  have h₂ := hP _ _ (blur_comm A u.slow ht (by positivity) h I)
  rw [map_sub] at h₂
  rw [← map_sub,← blur_sub,solve_identity u hm,blur_sub,blur_scale,← move_blur,
    map_sub,map_smul,smul_eq_mul]
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

theorem box_poisson (hP : Normal P) (hm : 0 < μ) (he : Equation u P (z::I) μ α β)
    (h : Balance A P z I a b c) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht : 0 < t) {B : ℕ} (hB : 0 < B) (k : ℕ) (hk : t ≤ B^k)
    {f : X → ℝ} (hf : Bounded f 1) :
    |P f - P (replaceAt u μ f)| ≤
      2*((I.length+1:ℝ)*(factor I.length k * (a*t+2*b+2*c*B))) +
      (α*(6/√μ) + β*(2*(6/√μ)/t) + (I.length+1:ℝ)*(t*(6/√μ))) := by
  have hq : Bounded (replaceAt u μ f) 1 := fun _ => mean_le hm (fun _ => hf _)
  have h₁ := ladder_blur h ha hb hc ht hB k hk hf
  have h₂ := ladder_blur h ha hb hc ht hB k hk hq
  have h₃ := smooth_equation u hP hm he ht hf
  rw [List.length_cons,Nat.cast_add,Nat.cast_one] at h₃
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith only [h₁,h₂,h₃]

end
end Conditioning.Bridges
