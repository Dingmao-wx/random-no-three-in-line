import ScoreShift
import IsolateChange

/-! Control the change of all the isolates together. No regional displacement bounds. -/
namespace Conditioning.Stein
open Finset Real Decouple
noncomputable section
variable {α : Type*} [DecidableEq α] [Fintype α] {p : ℝ}
  (H : Finset (Finset α)) (w : Score α)

def isoSD (p : ℝ) := rms p (fun s => isolatedCount H s - avg p univ (isolatedCount H))

theorem isolate_drift (hp : 0 ≤ p) (hu : p ≤ 1) :
    |w.step p (fun s x => isolatedCount H (insert x s) - isolatedCount H s)| ≤
      w.cost p * isoSD H p := by
  let f := fun s => isolatedCount H s - avg p univ (isolatedCount H)
  have h := w.endpoints hp hu f f le_rfl le_rfl
  simpa only [f,sub_self,mul_zero,sub_zero,sub_sub_sub_cancel_right,isoSD] using h

theorem isolate_motion (hp : 0 ≤ p) (hu : p ≤ 1) :
    w.step p (fun s x => |isolatedCount H (insert x s) - isolatedCount H s|) ≤
      2 * avg p univ (isolatedCount H) + w.cost p * isoSD H p := by
  let f := fun s x => isolatedCount H (insert x s) - isolatedCount H s
  have hh : w.step p (fun s x => |f s x|) ≤
      w.step p (fun s x => 2 * eligible H x s - f s x) := by
    refine w.step_mono hp hu fun s x => abs_le.mpr ⟨?_,?_⟩
    · have hn : 0 ≤ eligible H x s := by unfold eligible; split <;> norm_num
      linarith
    · have he : f s x ≤ eligible H x s := isolate_step H s x
      linarith
  rw [w.step_sub,w.step_scale] at hh
  have hd : |w.step p f| ≤ w.cost p * isoSD H p := isolate_drift H w hp hu
  exact hh.trans (by linarith only [(abs_le.mp hd).1,isolate_gain H w hp hu])

theorem residual_defect (hp : 0 ≤ p) (hu : p ≤ 1) {r m : Finset α → ℕ}
    (he : ∀ s, r s + (iso H s).card = m s) :
    w.defect p r ≤ w.defect p m + (2 * avg p univ (isolatedCount H) + w.cost p * isoSD H p) := by
  refine le_trans ?_ (add_le_add le_rfl (isolate_motion H w hp hu))
  rw [Score.defect,Score.defect,← w.step_add]
  refine w.step_mono hp hu fun s x => ?_
  have ht : (r (insert x s):ℝ) - ↑(r s+1) =
      ((m (insert x s):ℝ) - ↑(m s+1)) - (isolatedCount H (insert x s) - isolatedCount H s) := by
    rw [← he,← he,isolatedCount,isolatedCount]
    push_cast
    ring
  simp only [ht]
  exact abs_sub ..

theorem residual_shift (hp : 0 ≤ p) (hu : p ≤ 1) (hl : 0 < w.total p)
    {r m : Finset α → ℕ} (he : ∀ s, r s + (iso H s).card = m s) :
    Translation p r (w.cost p / w.total p)
      (2 * (w.defect p m + (2 * avg p univ (isolatedCount H) + w.cost p * isoSD H p)) /
        w.total p) :=
  w.translation hp hu hl r (residual_defect H w hp hu he)

end
end Conditioning.Stein
