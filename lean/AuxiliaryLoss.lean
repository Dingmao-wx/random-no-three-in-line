import OrdinaryMove

/-! Bound rejected vacant arrivals and lost isolates with the same square budget. -/
namespace Conditioning.Bridges
open Finset Real Decouple Stein Slices
noncomputable section
variable {α : Type*} [DecidableEq α] [Fintype α] {p : ℝ}
variable {m K : ℕ} (H : Finset (Finset α))
variable (r : Finset α → ℕ)

variable (G : Links α K) (w : Score α) {d : ℝ}

def failure (s : Finset α) :=
  ∑ x ∈ univ \ s, w.val x (insert x s) * |height r (insert x s) - ↑(r s+1)|

theorem failure_eq (s : Finset α) :
    failure r w s + w.incoming s = lost w r s := by
  let f := fun x => w.val x (insert x s) * |height r (insert x s) - ↑(r s+1)|
  have he : w.incoming s = ∑ x ∈ s, f x := by
    apply sum_congr rfl
    intro x hx
    simp [f,height,insert_eq_of_mem hx]
  rw [he]
  exact sum_sdiff (subset_univ s)

theorem failure_le (hc : Certified G w r) (hd : 0 < d) (s : Finset α) :
    failure r w s ≤ K * (height r s * d + loadSum G w s / d) := by
  obtain ⟨T,hs,hT,h⟩ := lost_cover G w r hc s
  have ht := cut_load G w s T hs hd
  rw [hT] at ht
  rw [← failure_eq,add_comm] at h
  exact (le_of_add_le_add_left h).trans (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))

theorem damage_le (hg : Detects H G w) (hd : 0 < d) (s : Finset α) :
    damage H w s ≤ K * ((freeWeight H univ).incoming s * d + loadSum G w s / d) := by
  rw [all_in]
  exact (damage_cover H G w hg s).trans (mul_le_mul_of_nonneg_left
    (cut_load G w s (iso H s) sdiff_subset hd) (Nat.cast_nonneg _))

def cost (w : Score α) (K : ℕ) (p d a : ℝ) :=
  (K:ℝ) * (a*d + 27648*((Fintype.card α:ℝ) * (p * secondBudget w p)) / d)

theorem average_cut (h : Central α p m) (hd : 0 < d)
    (f g : Finset α → ℝ) {a : ℝ} (ha : slice univ m g ≤ a)
    (hf : ∀ s, f s ≤ K * (g s*d + loadSum G w s / d)) :
    slice univ m f ≤ cost w K p d a := by
  refine (level_mono (m := m) fun s _ => hf s).trans ?_
  simp only [cost,mul_comm (g _),div_eq_inv_mul,level_scale,level_add]
  rw [mul_comm a]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ha hd.le)
    (mul_le_mul_of_nonneg_left (slice_witness G w h) (by positivity))) (Nat.cast_nonneg _)

theorem rank_failure (h : Central α p m) (hc : Certified G w r) (hr : Monotone r)
    (hd : 0 < d) :
    slice univ m (failure r w) ≤ cost w K p d (1024 * avg p univ (height r)) := by
  refine average_cut G w h hd _ (height r) ?_ (failure_le r G w hc hd)
  exact up_slice h (fun _ => Nat.cast_nonneg _) (fun _ _ hs => Nat.cast_le.mpr (hr hs))

theorem auxiliary_damage (h : Central α p m) (hg : Detects H G w) (hd : 0 < d) :
    slice univ m (damage H w) ≤ cost w K p d (2048 * (freeWeight H univ).total p) :=
  average_cut G w h hd _ _ (incoming_slice (freeWeight H univ) h) (damage_le H G w hg hd)

end
end Conditioning.Bridges
