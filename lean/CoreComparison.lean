import FreeInsertion
import PoissonEquation

/-! Poisson approximation jointly with every label preserved by a free insertion. -/
namespace Conditioning.Stein
open Finset Real Filter Topology Decouple
noncomputable section
variable {α β : Type*} [DecidableEq α] [Fintype α]
  (H : Finset (Finset α)) (R : Finset α)
  {p μ : ℝ} {L : Finset α → β}

omit [DecidableEq α] in
theorem avg_sub (p : ℝ) (f g : Finset α → ℝ) :
    avg p univ f - avg p univ g = avg p univ (fun s => f s - g s) := by
  simp only [avg,mul_sub,sum_sub_distrib]

omit [DecidableEq α] in
theorem avg_abs (hp : 0 ≤ p) (hu : p ≤ 1) (f : Finset α → ℝ) :
    |avg p univ f| ≤ avg p univ (fun s => |f s|) := by
  have := sub_nonneg.mpr hu
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ bernWeight univ p s by unfold bernWeight; positivity)])

theorem avg_rms (hp : 0 ≤ p) (hu : p ≤ 1) (f : Finset α → ℝ) :
    avg p univ (fun s => |f s|) ≤ √(avg p univ fun s => (f s)^2) := by
  let b := avg p univ fun s => |f s|
  have he : b^2 ≤ avg p univ (fun s => (f s)^2) := by
    have h : avg p univ (fun _ : Finset α => 0) ≤
        avg p univ (fun s => (f s)^2 + (-2*b)*|f s| + b^2) := by
      apply avg_mono hp hu
      intro s _
      nlinarith [sq_nonneg (|f s|-b),sq_abs (f s)]
    rw [avg_const] at h
    have ha : avg p univ (fun s => (f s)^2 + (-2*b)*|f s| + b^2) =
        avg p univ (fun s => (f s)^2) + (-2*b)*b + b^2 := by
      conv_rhs => rhs; rw [← avg_const p (b^2) (univ : Finset α)]
      conv_rhs => lhs; rhs; rhs; unfold b
      simp only [avg,mul_add,sum_add_distrib,mul_sum,mul_left_comm (-2*b)]
    rw [ha] at h
    linarith
  exact (le_abs_self b).trans ((Real.sqrt_sq_eq_abs b).symm.le.trans (Real.sqrt_le_sqrt he))

def jointGap (p μ : ℝ) (L : Finset α → β) (h : β → ℕ → ℝ) :=
  avg p univ (fun s => h (L s) (number H R s)) -
    avg p univ (fun s => mean μ (h (L s)))

theorem gap_identity (p : ℝ) (hm : 0 < μ) (hl : Invariant H R L) (h : β → ℕ → ℝ) :
    jointGap H R p μ L h = avg p univ (fun s =>
      (μ - potential H R p s) * solution μ (h (L s)) (number H R s + 1) -
      p * number H R s * (solution μ (h (L s)) (number H R s) -
        solution μ (h (L s)) (number H R s + 1))) := by
  rw [jointGap,avg_sub]
  simp_rw [← stein_equation hm]
  rw [← avg_sub,size_identity H R p hl (fun b => solution μ (h b)),avg_sub]
  exact avg_congr _ fun _ _ => by ring

theorem gap_bound (hp : 0 ≤ p) (hu : p ≤ 1) (hm : 0 < μ)
    (he : avg p univ (fun s => (number H R s:ℝ)) = μ) (hl : Invariant H R L)
    {h : β → ℕ → ℝ} {A : ℝ} (ha : 0 ≤ A)
    (hh : ∀ b j, |solution μ (h b) j| ≤ A) :
    |jointGap H R p μ L h| ≤ A *
      (√(avg p univ fun s => (μ - potential H R p s)^2) + 2*p*μ) := by
  let D := fun s => μ - potential H R p s
  rw [gap_identity H R p hm hl]
  refine (avg_abs hp hu _).trans ?_
  calc
    _ ≤ avg p univ (fun s => A * |D s| + (A*(2*p)) * (number H R s:ℝ)) := by
      apply avg_mono hp hu
      intro s _
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul,mul_comm A]
        exact mul_le_mul_of_nonneg_left (hh _ _) (abs_nonneg _)
      · rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ p * (number H R s:ℝ))]
        refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
          (add_le_add (hh (L s) _) (hh (L s) _)))
          (by positivity : 0 ≤ p * (number H R s:ℝ))).trans_eq ?_
        ring
    _ ≤ _ := by
      rw [avg_linear,he,mul_add,← mul_assoc (A) (2*p)]
      exact add_le_add (mul_le_mul_of_nonneg_left (avg_rms hp hu D) ha) le_rfl

theorem core_comparison (hp : 0 ≤ p) (hu : p ≤ 1) (hm : 0 < μ)
    (he : avg p univ (fun s => (number H R s:ℝ)) = μ) (hl : Invariant H R L)
    {h : β → ℕ → ℝ} (hh : ∀ b j, |h b j| ≤ 1) :
    |jointGap H R p μ L h| ≤ 6 / √μ *
      (√(avg p univ fun s => (μ - potential H R p s)^2) + 2*p*μ) := by
  exact gap_bound H R hp hu hm he hl (by positivity) (fun b => solution_bound hm (hh b))

end
end Conditioning.Stein
