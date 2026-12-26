import CentralSlices

/-! Centering, deletion and insertion on a fixed-size sample. -/
namespace Conditioning.Bridges
open Finset Real Decouple Stein Slices
noncomputable section
variable {α : Type*} [DecidableEq α] [Fintype α] {p : ℝ}

variable {m : ℕ} (w : Score α)

theorem deviation (h : Central α p m) {f : Finset α → ℝ} (ha : Antitone f) (a : ℝ) :
    slice univ m (fun s => |f s - a|) ≤ 1024 * avg p univ (fun s => |f s - a|) := by
  let u := fun s => max (f s - a) 0
  let v := fun s => max (a - f s) 0
  have hu := down_slice h (f := u) (fun s => le_max_right ..)
    (fun _ _ hs => max_le_max (sub_le_sub_right (ha hs) a) le_rfl)
  have hv := up_slice h (f := v) (fun s => le_max_right ..)
    (fun _ _ hs => max_le_max (sub_le_sub_left (ha hs) a) le_rfl)
  have he (s) : |f s - a| = u s + v s := by
    unfold u v
    rcases le_total (f s) a with hh | hh
    · rw [abs_of_nonpos (sub_nonpos.mpr hh),max_eq_right (sub_nonpos.mpr hh),
        max_eq_left (sub_nonneg.mpr hh)]; ring
    rw [abs_of_nonneg (sub_nonneg.mpr hh),max_eq_left (sub_nonneg.mpr hh),
      max_eq_right (sub_nonpos.mpr hh),add_zero]
  simp_rw [he]
  unfold slice avg at *
  simp only [sum_add_distrib,add_div,mul_add]
  exact add_le_add hu hv

def excess (a : ℝ) (s : Finset α) := max (w.incoming s - a*s.card) 0

omit [Fintype α] in
theorem erase_lower (s : Finset α) {x : α} (hx : x ∈ s) :
    w.incoming s - w.val x s ≤ w.incoming (s.erase x) := by
  unfold Score.incoming
  rw [← add_sum_erase s (fun y => w.val y s) hx,add_sub_cancel_left]
  exact sum_le_sum fun y _ => w.anti y (erase_subset ..)

omit [Fintype α] in
theorem excess_drop {a : ℝ} (ha : 0 ≤ a) : Deletion (excess w a) := by
  refine ⟨fun s => le_max_right ..,?_,?_⟩
  · intro s
    refine max_le (le_trans (sub_le_self _ (by positivity)) ?_) (by positivity)
    exact (sum_le_sum (fun y _ => w.cap y s)).trans_eq (by simp)
  intro s
  unfold excess
  rcases le_total (w.incoming s - a*s.card) 0 with h | h
  · rw [max_eq_right h,mul_zero]
    exact sum_nonneg fun _ _ => le_max_right ..
  rw [max_eq_left h]
  refine le_trans ?_ (sum_le_sum (fun x hx => le_trans
    (show w.incoming s - w.val x s - a*(s.card-1:ℝ) ≤ w.incoming (s.erase x) -
        a*(s.erase x).card by
      rw [card_erase_of_mem hx,Nat.cast_sub (card_pos.mpr ⟨x,hx⟩),Nat.cast_one]
      exact sub_le_sub_right (erase_lower w s hx) _) (le_max_left _ 0)))
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  unfold Score.incoming
  exact le_of_eq (by ring)

omit [Fintype α] in
theorem insert_identity (v : Finset α) (hm : m < v.card) (g : Finset α → ℝ) :
    slice v (m+1) (fun s => w.incoming s * g s) =
      ((m:ℝ)+1) / (↑(v.card-m:ℕ):ℝ) *
      slice v m (fun s => ∑ x ∈ v \ s, w.val x (insert x s) * g (insert x s)) := by
  have he : (v.card.choose (m+1):ℝ)*((m:ℝ)+1) =
      (v.card.choose m:ℝ)*(↑(v.card-m:ℕ):ℝ) := by exact_mod_cast Nat.choose_succ_right_eq _ _
  have h₁ : (0:ℝ) < v.card.choose (m+1) := by exact_mod_cast Nat.choose_pos hm
  have h₂ : (0:ℝ) < v.card.choose m := by exact_mod_cast Nat.choose_pos hm.le
  have h₃ : (0:ℝ) < (↑(v.card-m:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hm
  rw [slice,slice,← Factorial.peel v m (fun s x => w.val x (insert x s) * g (insert x s))]
  have hd (s : Finset α) : (∑ x ∈ s, w.val x (insert x (s.erase x)) *
      g (insert x (s.erase x))) = w.incoming s * g s := by
    rw [Score.incoming,sum_mul]
    exact sum_congr rfl fun x hx => by rw [insert_erase hx]
  simp_rw [hd]
  rw [div_mul_div_comm,div_eq_div_iff (by positivity) (by positivity),mul_comm _ (v.card.choose m:ℝ),
    ← he]
  ring

end
end Conditioning.Bridges
