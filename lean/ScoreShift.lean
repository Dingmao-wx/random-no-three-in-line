import ScoreMoment

/-! Translation from scored insertions. Displacement is paid once per interval. -/
namespace Conditioning.Stein
open Finset Real Decouple
noncomputable section
variable {α : Type*} [DecidableEq α] [Fintype α] {p : ℝ}

namespace Score
variable (w : Score α)

theorem step_add (p : ℝ) (u v : Finset α → α → ℝ) :
    w.step p (fun s x => u s x + v s x) = w.step p u + w.step p v := by
  simp only [step,avg,mul_add,sum_add_distrib]

theorem step_scale (p c : ℝ) (u : Finset α → α → ℝ) :
    w.step p (fun s x => c * u s x) = c * w.step p u := by
  simp only [step,avg,mul_sum,mul_left_comm c]

theorem step_abs (hp : 0 ≤ p) (hu : p ≤ 1) (f : Finset α → α → ℝ) :
    |w.step p f| ≤ w.step p (fun s x => |f s x|) := by
  refine (avg_abs hp hu _).trans (avg_mono hp hu fun s _ => ?_)
  exact (abs_sum_le_sum_abs ..).trans_eq (sum_congr rfl fun x _ => by
    rw [abs_mul,abs_of_nonneg (w.mass_pos hp s x)])

def defect (p : ℝ) (r : Finset α → ℕ) :=
  w.step p (fun s x => |(r (insert x s):ℝ) - ↑(r s+1)|)

theorem interval (hp : 0 ≤ p) (hu : p ≤ 1) (r : Finset α → ℕ)
    {g : ℕ → ℝ} (hg : ∀ i, |g i| ≤ 1) (j m : ℕ) :
    w.total p * |avg p univ (fun s => g (r s + (j+m))) - avg p univ (fun s => g (r s+j))| ≤
      w.cost p * m + 2 * w.defect p r := by
  let f := intervalTest g j m
  let u := fun s => f (r s)
  let v := fun s => f (r s+1)
  have he := w.endpoints hp hu u v
    (rms_bound hp hu (Nat.cast_nonneg m) (fun _ => interval_bound hg ..))
    (rms_bound hp hu (Nat.cast_nonneg m) (fun _ => interval_bound hg ..))
  have hb : |w.step p (fun s x => u (insert x s) - v s)| ≤ 2 * w.defect p r := by
    rw [defect,← w.step_scale]
    exact (w.step_abs hp hu _).trans (w.step_mono hp hu fun _ _ => interval_lip hg ..)
  have hh : avg p univ (fun s => g (r s + (j+m))) - avg p univ (fun s => g (r s+j)) =
      avg p univ v - avg p univ u := by
    rw [avg_sub,avg_sub]
    exact avg_congr p fun _ _ => (interval_step ..).symm
  rw [hh,abs_sub_comm]
  refine (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)).trans ?_
  rw [← abs_mul]
  have ht := abs_sub_le (w.total p * (avg p univ u - avg p univ v))
    (w.step p (fun s x => u (insert x s) - v s)) 0
  rw [sub_zero,sub_zero,abs_sub_comm] at ht
  exact ht.trans (add_le_add he hb)

theorem translation (hp : 0 ≤ p) (hu : p ≤ 1) (hl : 0 < w.total p)
    (r : Finset α → ℕ) {B : ℝ} (hb : w.defect p r ≤ B) :
    Translation p r (w.cost p / w.total p) (2 * B / w.total p) := by
  intro g hg i j
  have h (x y : ℕ) (hy : y ≤ x) :
      |avg p univ (fun s => g (r s + x)) - avg p univ (fun s => g (r s+y))| ≤
      w.cost p / w.total p * |(x:ℝ)-y| + 2 * B / w.total p := by
    rw [div_mul_eq_mul_div,← add_div,le_div_iff₀ hl,mul_comm _ (w.total p)]
    have he := w.interval hp hu r hg y (x-y)
    rw [Nat.add_sub_of_le hy,Nat.cast_sub hy] at he
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hy : (y:ℝ) ≤ x))]
    exact he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (by norm_num)))
  rcases le_total j i with he|he
  · exact h i j he
  · rw [abs_sub_comm,abs_sub_comm (i:ℝ)]
    exact h j i he

end Score
end
end Conditioning.Stein
