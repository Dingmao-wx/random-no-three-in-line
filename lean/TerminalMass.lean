import VacantMass

/-! A deleted score controls the upper tail. The mean correction recovers both tails. -/
namespace Conditioning.Bridges
open Finset Real Decouple Stein Slices
noncomputable section
variable {α : Type*} [DecidableEq α] [Fintype α] {p : ℝ}
variable {m : ℕ} {f g : Finset α → ℝ}

variable (w : Score α)
def surplusCost (p : ℝ) :=
  2048 * (√(w.spread p + w.total p) + w.total p / center α p * √(center α p))

def targetCost (m : ℕ) (p : ℝ) := 2 * surplusCost w p + sourceCost w m p

theorem excess_avg (h : Central α p m) :
    avg p univ (excess w (w.total p / center α p)) ≤
      √(w.spread p + w.total p) + w.total p / center α p * √(center α p) := by
  have hp := h.hp
  have hu : p ≤ 1 := by linarith [h.hu]
  have ht : 0 < center α p := by linarith [h.large]
  let a := w.total p / center α p
  have ha : 0 ≤ a := div_nonneg (total_pos w hp hu) ht.le
  have he : a * center α p = w.total p := div_mul_cancel₀ _ ht.ne'
  let u := fun s => |w.incoming s - w.total p|
  let v := fun s : Finset α => |(s.card:ℝ) - center α p|
  have hb (s : Finset α) : excess w a s ≤ 1*u s + a*v s := by
    unfold excess u v
    rw [one_mul]
    refine max_le ?_ (add_nonneg (abs_nonneg _) (mul_nonneg ha (abs_nonneg _)))
    have hh := mul_le_mul_of_nonneg_left (neg_le_abs ((s.card:ℝ) - center α p)) ha
    linarith only [he,hh,le_abs_self (w.incoming s - w.total p)]
  refine (avg_mono hp hu (fun s _ => hb s)).trans ?_
  rw [avg_linear,one_mul]
  exact add_le_add ((bern_abs hp hu (fun s => w.incoming s - w.total p)).trans
    (Real.sqrt_le_sqrt (w.incoming_var hp hu))) (mul_le_mul_of_nonneg_left (size_abs hp hu) ha)

theorem surplus_error (h : Central α p m) :
    slice univ m (fun s => max (w.incoming s - w.total p) 0) ≤ surplusCost w p := by
  have hu : p ≤ 1 := by linarith [h.hu]
  have ht : 0 < center α p := by linarith [h.large]
  have ha := div_nonneg (total_pos w h.hp hu) ht.le
  refine le_trans ?_ ((deletion_slice h (excess_drop w ha)).trans
    (mul_le_mul_of_nonneg_left (excess_avg w h) (by norm_num)))
  apply level_mono
  intro s hs
  rw [excess,hs]
  exact max_le_max (sub_le_sub_left ((mul_le_mul_of_nonneg_left h.hi ha).trans_eq
    (div_mul_cancel₀ _ ht.ne')) _) le_rfl

theorem target_error (h : Central α p m) (h' : Central α p (m+1)) :
    slice univ (m+1) (fun s => |w.incoming s - w.total p|) ≤ targetCost w m p := by
  have he (x : ℝ) : |x| = 2 * max x 0 - x := by
    rcases le_total 0 x with hx|hx
    · rw [max_eq_left hx,abs_of_nonneg hx]; ring
    rw [max_eq_right hx,abs_of_nonpos hx]; ring
  simp_rw [he]
  rw [level_sub,level_scale,level_sub,
    slice_const _ (show m+1 ≤ (univ : Finset α).card by simpa using h'.valid)]
  have hb := (abs_le.mp (mean_error w h h'.valid)).1
  unfold targetCost
  linarith only [hb,surplus_error w h']

omit [DecidableEq α] in
theorem diff_error (m : ℕ) (f g : Finset α → ℝ) (a b : ℝ) :
    slice univ m (fun s => |(f s - g s) - (a - b)|) ≤
      slice univ m (fun s => |f s-a|) + slice univ m (fun s => |g s-b|) := by
  rw [← level_add]
  exact level_mono fun s _ => by rw [sub_sub_sub_comm]; exact abs_sub ..

theorem auxiliary_errors (u : Score α) (h : Central α p m) (h' : Central α p (m+1)) :
    slice univ m (fun s => |(vacant w m s - vacant u m s) - (w.total p - u.total p)|) ≤
      sourceCost w m p + sourceCost u m p ∧
    slice univ (m+1) (fun s => |(w.incoming s - u.incoming s) - (w.total p - u.total p)|) ≤
      targetCost w m p + targetCost u m p :=
  ⟨(diff_error ..).trans (add_le_add (source_error w h) (source_error u h)),
   (diff_error ..).trans (add_le_add (target_error w h h') (target_error u h h'))⟩

end
end Conditioning.Bridges
