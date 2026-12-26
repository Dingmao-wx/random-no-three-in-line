import SliceTools

/-! Finite correction for occupied sites and rounding of the sample size.
Here m is the source level. The terminal sample has m + 1 elements. -/
namespace Conditioning.Bridges
open Finset Real Decouple Stein Slices
noncomputable section
variable {α : Type*} [DecidableEq α] [Fintype α] {p : ℝ}
variable {m : ℕ} {f g : Finset α → ℝ}

variable (w : Score α)

def rate (α : Type*) [Fintype α] (m : ℕ) :=
  ((m:ℝ)+1) / (↑(Fintype.card α-m:ℕ):ℝ)

def vacant (m : ℕ) (s : Finset α) :=
  rate α m * ∑ x ∈ univ \ s, w.val x (insert x s)

def sourceCost (m : ℕ) (p : ℝ) :=
  rate α m / p * (1024 * √(w.spread p)) +
    |rate α m / p - 1| * w.total p + rate α m * (2048 * w.total p)

omit [DecidableEq α] in
theorem rate_nn (α : Type*) [Fintype α] (m : ℕ) : 0 ≤ rate α m := by
  unfold rate
  positivity

theorem vacant_split (hp : 0 < p) (m : ℕ) (s : Finset α) :
    vacant w m s = rate α m / p * w.out p s - rate α m * w.incoming s := by
  let f := fun x => w.val x (insert x s)
  have he : w.out p s = p * ∑ x, f x := by simp only [Score.out,Score.mass,mul_sum,f]
  have hh : w.incoming s = ∑ x ∈ s, f x :=
    sum_congr rfl fun x hx => by simp [f,insert_eq_of_mem hx]
  rw [he,hh,← mul_assoc,div_mul_cancel₀ _ hp.ne',← mul_sub,
    ← sum_sdiff_eq_sub (subset_univ s)]
  rfl

theorem vacant_mean (hm : m < Fintype.card α) :
    slice univ (m+1) w.incoming = slice univ m (vacant w m) := by
  have hh := insert_identity w univ (show m < (univ : Finset α).card by simpa) (fun _ => 1)
  simp only [mul_one,card_univ] at hh
  rw [hh]
  exact (level_scale m (rate α m) (fun s => ∑ x ∈ univ \ s, w.val x (insert x s))).symm

theorem source_error (h : Central α p m) :
    slice univ m (fun s => |vacant w m s - w.total p|) ≤ sourceCost w m p := by
  have hu : p ≤ 1 := by linarith [h.hu]
  have hp : 0 < p := by
    by_contra! hn
    have he := le_antisymm hn h.hp
    have hh := h.large
    rw [center,he,mul_zero] at hh
    norm_num at hh
  have hq := rate_nn α m
  have hr := div_nonneg hq hp.le
  have hl := total_pos w hp.le hu
  have h₁ := (deviation h (w.out_anti hp.le) (w.total p)).trans
    (mul_le_mul_of_nonneg_left (bern_abs hp.le hu (fun s => w.out p s - w.total p))
      (by norm_num : (0:ℝ) ≤ 1024))
  have h₂ := incoming_slice w h
  let u := fun s => rate α m / p * |w.out p s - w.total p|
  let b := |rate α m / p - 1| * w.total p
  let v := fun s => rate α m * w.incoming s
  have he (s : Finset α) : |vacant w m s - w.total p| ≤ u s + b + v s := by
    have hj : 0 ≤ w.incoming s := sum_nonneg (fun x _ => w.pos x s)
    rw [vacant_split w hp,show rate α m / p * w.out p s - rate α m * w.incoming s -
      w.total p = rate α m / p * (w.out p s - w.total p) +
        (rate α m / p - 1) * w.total p - rate α m * w.incoming s by ring]
    refine (abs_sub ..).trans (add_le_add ((abs_add_le ..).trans ?_) ?_)
    · simp only [abs_mul,abs_of_nonneg hr,abs_of_nonneg hl,u,b,le_refl]
    · exact (abs_of_nonneg (mul_nonneg hq hj)).le
  refine (level_mono (m := m) (fun s _ => he s)).trans ?_
  unfold u v
  rw [level_add,level_add,level_scale m (rate α m / p),level_scale m (rate α m) w.incoming,
    slice_const _ (show m ≤ (univ : Finset α).card by simpa using h.valid)]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁ hr) le_rfl)
    (mul_le_mul_of_nonneg_left h₂ hq)

theorem mean_error (h : Central α p m) (hm : m < Fintype.card α) :
    |slice univ (m+1) w.incoming - w.total p| ≤ sourceCost w m p := by
  have hh := level_abs m (fun s => vacant w m s - w.total p)
  rw [level_sub,slice_const _ (show m ≤ (univ : Finset α).card by simpa using h.valid)] at hh
  rw [vacant_mean w hm]
  exact hh.trans (source_error w h)

end
end Conditioning.Bridges
