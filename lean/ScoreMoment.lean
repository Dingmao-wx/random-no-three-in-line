import SoftInsertion

/-! A single second moment controls both endpoint errors of weighted insertions. -/
namespace Conditioning.Stein
open Finset Real Decouple
noncomputable section
variable {α : Type*} [DecidableEq α] [Fintype α] {p : ℝ}

def rms (p : ℝ) (f : Finset α → ℝ) := √(avg p univ (fun s => f s ^ 2))

omit [DecidableEq α] in
theorem rms_mul (hp : 0 ≤ p) (hu : p ≤ 1) (f g : Finset α → ℝ) :
    |avg p univ (fun s => f s * g s)| ≤ rms p f * rms p g := by
  have h (s : Finset α) : 0 ≤ bernWeight univ p s := by
    have := sub_nonneg.mpr hu
    unfold bernWeight
    positivity
  rw [← Real.sqrt_sq_eq_abs,rms,rms,← Real.sqrt_mul
    (show 0 ≤ avg p univ (fun s => f s ^ 2) from
      sum_nonneg fun s _ => mul_nonneg (h s) (sq_nonneg _))]
  apply Real.sqrt_le_sqrt
  unfold avg
  exact sum_sq_le_sum_mul_sum_of_sq_eq_mul _
    (fun s _ => mul_nonneg (h s) (sq_nonneg _))
    (fun s _ => mul_nonneg (h s) (sq_nonneg _)) (fun s _ => by ring)

theorem rms_bound (hp : 0 ≤ p) (hu : p ≤ 1) {b : ℝ} (hb : 0 ≤ b) {f : Finset α → ℝ}
    (h : ∀ s, |f s| ≤ b) : rms p f ≤ b := by
  have he : avg p univ (fun s => f s ^ 2) ≤ avg p univ (fun _ : Finset α => b^2) := by
    refine avg_mono hp hu fun s _ => ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h s) 2
  rw [avg_const] at he
  exact (Real.sqrt_le_sqrt he).trans_eq (Real.sqrt_sq hb)

theorem avg_center (p a : ℝ) (f : Finset α → ℝ) (hf : avg p univ f = a) :
    avg p univ (fun s => (f s-a)^2) = avg p univ (fun s => f s ^ 2) - a^2 := by
  have he : avg p univ (fun s => (f s-a)^2) =
      avg p univ (fun s => f s ^ 2) - 2*a*avg p univ f + avg p univ (fun _ : Finset α => a^2) := by
    rw [avg,avg,avg,avg,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [he,hf,avg_const]
  ring

namespace Score
variable (w : Score α)
def spread (p : ℝ) := avg p univ (fun s => (w.out p s - w.total p)^2)
def cost (p : ℝ) := √(w.spread p + w.total p) + √(w.spread p)

theorem incoming_var (hp : 0 ≤ p) (hu : p ≤ 1) :
    avg p univ (fun s => (w.incoming s - w.total p)^2) ≤ w.spread p + w.total p := by
  rw [avg_center _ _ _ (w.incoming_mean p),spread,avg_center p (w.total p) (w.out p) rfl]
  linarith only [w.second hp hu]

theorem step_sub (p : ℝ) (u v : Finset α → α → ℝ) :
    w.step p (fun s x => u s x - v s x) = w.step p u - w.step p v := by
  simp only [step,avg,mul_sub,sum_sub_distrib]

theorem endpoints (hp : 0 ≤ p) (hu : p ≤ 1) (u v : Finset α → ℝ) {b : ℝ}
    (hu' : rms p u ≤ b) (hv : rms p v ≤ b) :
    |w.step p (fun s x => u (insert x s) - v s) -
      w.total p * (avg p univ u - avg p univ v)| ≤ w.cost p * b := by
  have he (f g : Finset α → ℝ) : avg p univ (fun s => f s * g s) -
      w.total p * avg p univ g = avg p univ (fun s => (f s - w.total p) * g s) := by
    rw [avg,avg,avg,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [w.step_sub,w.target,w.source,mul_sub,sub_sub_sub_comm,he,he,cost,add_mul]
  refine (abs_sub ..).trans (add_le_add ?_ ?_)
  · exact (rms_mul hp hu _ _).trans (mul_le_mul (Real.sqrt_le_sqrt (w.incoming_var hp hu))
      hu' (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  · exact (rms_mul hp hu _ _).trans (mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg _))

end Score
end
end Conditioning.Stein
