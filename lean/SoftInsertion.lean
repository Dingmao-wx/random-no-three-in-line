import ResidualMoves

/-! Insertion with a decreasing score. The test is always evaluated after forcing x. -/
namespace Conditioning.Stein
open Finset Real Decouple
noncomputable section

variable {α : Type*} [DecidableEq α] [Fintype α] {p : ℝ}

structure Score (α : Type*) where
  val : α → Finset α → ℝ
  pos : ∀ x s, 0 ≤ val x s
  cap : ∀ x s, val x s ≤ 1
  anti : ∀ x, Antitone (val x)

namespace Score
variable (w : Score α)

def mass (p : ℝ) (s : Finset α) (x : α) := p * w.val x (insert x s)
def out (p : ℝ) (s : Finset α) := ∑ x, w.mass p s x
def incoming (s : Finset α) := ∑ x ∈ s, w.val x s
def total (p : ℝ) := avg p univ (w.out p)
def step (p : ℝ) (f : Finset α → α → ℝ) :=
  avg p univ (fun s => ∑ x, w.mass p s x * f s x)

omit [Fintype α] in
theorem mass_pos (hp : 0 ≤ p) (s : Finset α) (x : α) :
    0 ≤ w.mass p s x := mul_nonneg hp (w.pos ..)

theorem step_mono (hp : 0 ≤ p) (hu : p ≤ 1) {f g : Finset α → α → ℝ}
    (h : ∀ s x, f s x ≤ g s x) : w.step p f ≤ w.step p g :=
  avg_mono hp hu fun s _ => sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (h s x) (w.mass_pos hp s x)

theorem source (p : ℝ) (f : Finset α → ℝ) :
    w.step p (fun s _ => f s) = avg p univ (fun s => w.out p s * f s) := by
  simp only [step,out,sum_mul]

theorem target (p : ℝ) (f : Finset α → ℝ) :
    w.step p (fun s x => f (insert x s)) = avg p univ (fun s => w.incoming s * f s) := by
  let g := fun (x : α) (s : Finset α) => w.val x s * f s
  have he (x : α) :
      avg p univ (fun s => w.mass p s x * f (insert x s)) = avg p univ (mark {x} (g x)) := by
    rw [force_one (mem_univ x),avg,avg,mul_sum]
    exact sum_congr rfl fun s _ => by simp only [mass,g,put]; ring
  have h (s : Finset α) : w.incoming s * f s = ∑ x, mark {x} (g x) s := by
    simp only [mark,singleton_subset_iff,← sum_filter,g,incoming,sum_mul]
    simp
  simp_rw [h]
  unfold step avg
  simp_rw [mul_sum]
  rw [sum_comm,sum_comm (t := (univ : Finset α))]
  exact sum_congr rfl fun x _ => he x

theorem incoming_mean (p : ℝ) : avg p univ w.incoming = w.total p := by
  have h := (w.target p (fun _ => 1)).symm.trans (w.source p (fun _ => 1))
  simpa [total] using h

theorem out_anti (hp : 0 ≤ p) : Antitone (w.out p) := by
  intro s t h
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (w.anti x (insert_subset_insert x h)) hp

omit [Fintype α] in
theorem incoming_step (s : Finset α) (x : α) :
    w.incoming (insert x s) ≤ w.incoming s + 1 := by
  by_cases hx : x ∈ s
  · rw [insert_eq_of_mem hx]; linarith
  rw [incoming,sum_insert hx,add_comm,incoming]
  exact add_le_add (sum_le_sum fun y _ => w.anti y (subset_insert ..)) (w.cap ..)

theorem second (hp : 0 ≤ p) (hu : p ≤ 1) :
    avg p univ (fun s => w.incoming s ^ 2) ≤
      avg p univ (fun s => w.out p s ^ 2) + w.total p := by
  have h := w.step_mono hp hu w.incoming_step
  rw [w.target,w.source] at h
  have h' := w.step_mono hp hu (fun s x => w.out_anti hp (subset_insert x s))
  rw [w.target,w.source] at h'
  have he : avg p univ (fun s => w.out p s * (w.incoming s + 1)) =
      avg p univ (fun s => w.incoming s * w.out p s) + w.total p := by
    simp only [total,avg,mul_add,mul_one,sum_add_distrib,mul_comm (w.incoming _)]
  simp only [sq]
  rw [he] at h
  exact h.trans (add_le_add h' le_rfl)

end Score
end
end Conditioning.Stein
