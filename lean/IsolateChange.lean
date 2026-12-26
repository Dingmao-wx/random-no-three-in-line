import SoftInsertion

/-! Only the arriving point can be a new isolate. -/
namespace Conditioning.Stein
open Finset Real Decouple
noncomputable section
variable {α : Type*} [DecidableEq α] [Fintype α] {p : ℝ}
  (H : Finset (Finset α))

def isolatedCount (s : Finset α) := ((iso H s).card : ℝ)

omit [Fintype α] in
theorem isolate_step (s : Finset α) (x : α) :
    isolatedCount H (insert x s) - isolatedCount H s ≤ eligible H x s := by
  rw [eligible,isolatedCount,isolatedCount]
  split
  · rename_i hf
    rw [insert_iso H hf,sub_le_iff_le_add',← Nat.cast_one (R := ℝ),← Nat.cast_add]
    exact_mod_cast card_insert_le x (iso H s)
  · rename_i hf
    rw [sub_nonpos,Nat.cast_le]
    refine card_le_card fun y hy => ?_
    obtain ⟨h,hc⟩ := mem_sdiff.mp hy
    exact mem_sdiff.mpr ⟨(mem_insert.mp h).resolve_left (fun he => hf (he ▸ hy)),
      fun h' => hc (core_mono H (subset_insert ..) h')⟩

theorem isolated_mean (p : ℝ) :
    avg p univ (isolatedCount H) = avg p univ (potential H univ p) := by
  simpa only [number,univ_inter,isolatedCount] using mean_identity H univ p

theorem isolate_gain (w : Score α) (hp : 0 ≤ p) (hu : p ≤ 1) :
    w.step p (fun s x => eligible H x s) ≤ avg p univ (isolatedCount H) := by
  rw [isolated_mean]
  refine avg_mono hp hu fun s _ => sum_le_sum fun x _ => ?_
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hp (w.cap ..))
    (by simp only [eligible]; split <;> norm_num)

end
end Conditioning.Stein
