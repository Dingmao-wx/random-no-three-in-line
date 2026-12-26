import LinkRows

/-! The measure on directed vacant insertions, with both marginals explicit. -/
namespace Conditioning.Bridges
open Finset Real Decouple Stein Slices
noncomputable section
variable {α : Type*} [DecidableEq α] [Fintype α] {p : ℝ}
variable {m K : ℕ} (H : Finset (Finset α))
variable (r : Finset α → ℕ)

def flow (m : ℕ) (f : Finset α → α → ℝ) :=
  rate α m * slice univ m (fun s => ∑ x ∈ univ \ s, f s x)

variable {f g : Finset α → α → ℝ}
theorem flow_le (h : ∀ s x, x ∉ s → |f s x| ≤ g s x) (m : ℕ) :
    |flow m f| ≤ flow m g := by
  rw [flow,flow,abs_mul,abs_of_nonneg (rate_nn α m)]
  refine mul_le_mul_of_nonneg_left ((level_abs ..).trans (level_mono fun s _ => ?_)) (rate_nn ..)
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun x hx => h s x (mem_sdiff.mp hx).2)

theorem flow_add (m : ℕ) (f g : Finset α → α → ℝ) :
    flow m (fun s x => f s x + g s x) = flow m f + flow m g := by
  simp only [flow,sum_add_distrib,level_add,mul_add]

theorem flow_scale (m : ℕ) (a : ℝ) (f : Finset α → α → ℝ) :
    flow m (fun s x => a * f s x) = a * flow m f := by
  simp only [flow,← mul_sum,level_scale,mul_left_comm a]

theorem white_flux (hm : m < Fintype.card α) (f : Finset α → ℝ) :
    flow m (fun s x => f (insert x s) - f s) =
      ((m:ℝ)+1) * (slice univ (m+1) f - slice univ m f) := by
  have hh := flux_balance (white α) hm f f
  have h₁ : slice univ (m+1) (fun s => (white α).incoming s * f s) =
      ((m:ℝ)+1) * slice univ (m+1) f := by
    rw [← level_scale,slice,slice]
    congr 1
    exact sum_congr rfl fun s hs => by simp [white,Score.incoming,(mem_powersetCard.mp hs).2]
  have h₂ : slice univ m (fun s => vacant (white α) m s * f s) =
      ((m:ℝ)+1) * slice univ m f := by
    rw [← level_scale,slice,slice]
    congr 1
    apply sum_congr rfl
    intro s hs
    have hn : (↑(Fintype.card α - m : ℕ):ℝ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt hm).ne'
    simp only [vacant,white,sum_const,nsmul_eq_mul,mul_one,rate,card_sdiff (subset_univ s),
      card_univ,(mem_powersetCard.mp hs).2,div_mul_cancel₀ _ hn]
  rw [h₁,h₂,← mul_sub] at hh
  simpa only [flux,white,one_mul,flow] using hh

theorem flow_free (hm : m < Fintype.card α) (h : Central α p (m+1)) :
    flow m (fun s x => (freeWeight H univ).val x (insert x s)) ≤
      2048 * (freeWeight H univ).total p := by
  refine le_trans ?_ (incoming_slice (freeWeight H univ) h)
  rw [vacant_mean _ hm,flow]
  exact (level_scale m (rate α m) _).symm.le

def height (s : Finset α) := (r s:ℝ)

theorem flow_rank (hd : Deletion (height r)) (hr : Monotone r) (h : Central α p (m+1)) :
    flow m (fun s x => height r (insert x s) - height r s) ≤
      1024 * avg p univ (height r) := by
  have hm : m < Fintype.card α := h.valid
  have hh := hd.step (v := univ) (by rw [card_univ]; exact hm)
  rw [white_flux hm]
  refine le_trans ?_ (up_slice h hd.nn (show Monotone (height r) from
    fun _ _ hs => Nat.cast_le.mpr (hr hs)))
  linarith only [hh]

end
end Conditioning.Bridges
