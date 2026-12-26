import SliceChanges

/-! Finite expectation and absolute deviation bounds on two sampling laws. -/
namespace Conditioning.Bridges
open Finset Real Decouple Stein Slices
noncomputable section
variable {α : Type*} [DecidableEq α] [Fintype α] {p : ℝ}
variable {m : ℕ} {f g : Finset α → ℝ}

omit [DecidableEq α] in
theorem level_mono (h : ∀ s : Finset α, s.card = m → f s ≤ g s) :
    slice univ m f ≤ slice univ m g :=
  div_le_div_of_nonneg_right (sum_le_sum fun s hs => h s (mem_powersetCard.mp hs).2)
    (Nat.cast_nonneg _)

omit [DecidableEq α] in
theorem level_add (m : ℕ) (f g : Finset α → ℝ) :
    slice univ m (fun s => f s + g s) = slice univ m f + slice univ m g := by
  rw [slice,slice,slice,sum_add_distrib,add_div]

omit [DecidableEq α] in
theorem level_scale (m : ℕ) (a : ℝ) (f : Finset α → ℝ) :
    slice univ m (fun s => a*f s) = a * slice univ m f := by
  rw [slice,slice,← mul_sum,mul_div_assoc]

omit [DecidableEq α] in
theorem level_sub (m : ℕ) (f g : Finset α → ℝ) :
    slice univ m (fun s => f s - g s) = slice univ m f - slice univ m g := by
  rw [slice,slice,slice,sum_sub_distrib,sub_div]

omit [DecidableEq α] in
theorem level_abs (m : ℕ) (f : Finset α → ℝ) :
    |slice univ m f| ≤ slice univ m (fun s => |f s|) := by
  rw [slice,slice,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) ((univ : Finset α).card.choose m))]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs ..) (Nat.cast_nonneg _)

omit [DecidableEq α] in
theorem level_test (m : ℕ) (f : Finset α → ℝ) (a : ℝ) {H : ℝ} (hg : ∀ s, |g s| ≤ H) :
    |slice univ m (fun s => f s*g s) - a * slice univ m g| ≤
      H * slice univ m (fun s => |f s-a|) := by
  rw [← level_scale,← level_sub,← level_scale]
  refine (level_abs ..).trans (level_mono fun s _ => ?_)
  rw [← sub_mul,abs_mul,mul_comm H]
  exact mul_le_mul_of_nonneg_left (hg _) (abs_nonneg _)

theorem bern_abs (hp : 0 ≤ p) (hu : p ≤ 1) (f : Finset α → ℝ) :
    avg p univ (fun s => |f s|) ≤ √(avg p univ (fun s => f s ^ 2)) := by
  have h := rms_mul hp hu (fun s => |f s|) (fun _ => 1)
  simp only [rms,mul_one,sq_abs,one_pow,avg_const,Real.sqrt_one] at h
  exact (le_abs_self _).trans h

theorem size_abs (hp : 0 ≤ p) (hu : p ≤ 1) :
    avg p univ (fun s : Finset α => |(s.card:ℝ)-center α p|) ≤ √(center α p) := by
  refine (bern_abs hp hu (fun s : Finset α => (s.card:ℝ)-center α p)).trans ?_
  apply Real.sqrt_le_sqrt
  have hh := (central_exact (univ : Finset α) p).2.1
  rw [central,card_univ,← mul_assoc] at hh
  exact hh.le.trans (mul_le_of_le_one_right (by positivity) (by linarith))

variable (w : Score α)
theorem total_pos (hp : 0 ≤ p) (hu : p ≤ 1) : 0 ≤ w.total p := by
  rw [Score.total,← avg_const p 0 (univ : Finset α)]
  exact avg_mono hp hu fun s _ => sum_nonneg fun x _ => w.mass_pos hp s x

theorem incoming_slice (h : Central α p m) :
    slice univ m w.incoming ≤ 2048 * w.total p := by
  have he : excess w 0 = w.incoming := by
    funext s
    rw [excess,zero_mul,sub_zero,Score.incoming,max_eq_left (sum_nonneg (fun x _ => w.pos x s))]
  have hh := deletion_slice h (excess_drop w (le_refl 0))
  rw [he,w.incoming_mean] at hh
  exact hh

end
end Conditioning.Bridges
