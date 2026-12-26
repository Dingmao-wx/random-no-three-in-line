import LastVisit

/-! A multiplicative upper bound for the birth rate far beyond the window. -/
namespace Conditioning.Arrival
open Finset Slices
noncomputable section
open scoped Classical
variable {α : Type*} [Fintype α] [DecidableEq α] {i j m : ℕ}

open Decouple

theorem late_rate (H : Finset (Finset α)) {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1)
    (ht : 4 ≤ Fintype.card α * p) (hm : 2*(Fintype.card α*p) ≤ m)
    (hN : m ≤ Fintype.card α) :
    rate H m * (Fintype.card α*p) ≤
      2 * avg p univ (fun s => ((iso H s).card:ℝ)) := by
  let V := (univ : Finset α)
  let f := fun s => ((iso H s).card:ℝ)
  let t := (V.card:ℝ)*p
  have he : (V.card:ℝ)*p = Fintype.card α*p := by simp [V]
  rw [← he] at ht hm ⊢
  have hm' : (0:ℝ) < m := by linarith
  have hr := rate_nn H m
  have h : avg p V (fun s => rate H m * s.card + 0*(1:ℝ)) ≤
      avg p V (fun s => 1*slice V s.card f + rate H m/2 * ((s.card:ℝ)-t)^2) := by
    apply avg_mono hp hu
    intro s hsub
    rw [zero_mul,add_zero,one_mul]
    by_cases hs : s.card ≤ m
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      rw [rate,div_mul_eq_mul_div,div_le_iff₀ hm',mul_comm,mul_comm _ (m:ℝ)]
      exact (isolated_deletion H).compare hs (by rw [card_univ]; exact hN)
    · refine le_add_of_nonneg_of_le ((isolated_deletion H).bounds (card_le_card hsub)).1 ?_
      have hj : (m:ℝ) ≤ s.card := by exact_mod_cast le_of_not_ge hs
      have hx : 4 ≤ (s.card:ℝ)-t := by unfold t; linarith
      have hy : t ≤ (s.card:ℝ)-t := by unfold t; linarith
      have hz : 2*(s.card:ℝ) ≤ ((s.card:ℝ)-t)^2 := by nlinarith
      linarith only [mul_le_mul_of_nonneg_left hz hr]
  rw [avg_linear,zero_mul,add_zero,size_expectation,avg_linear,one_mul,avg_slice] at h
  have hv : central V p 2 ≤ V.card*p := by
    rw [(central_exact V p).2.1]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hp (by linarith)) (by positivity)
  change rate H m * (V.card*p) ≤ avg p V f + rate H m/2 * central V p 2 at h
  change rate H m * (V.card*p) ≤ 2 * avg p V f
  linarith only [h,mul_le_mul_of_nonneg_left hv hr]

end
end Conditioning.Arrival
