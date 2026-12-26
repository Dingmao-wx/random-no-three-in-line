import SliceBracket
import ScoreMoment

/-! Constant mass on both sides of the central slices, with explicit constants. -/
namespace Conditioning.Bridges
open Finset Real Decouple Stein Slices
noncomputable section
variable {α : Type*} [DecidableEq α] [Fintype α] {p : ℝ}


def profile (x : ℝ) := x^2 - x^4/16 + 4*x - 1/8

theorem profile_le (x : ℝ) :
    profile x ≤ if 1/64 ≤ x ∧ x ≤ 8 then 128 else 0 := by
  unfold profile
  split
  · rename_i h
    nlinarith [sq_nonneg (x^2)]
  · rename_i h
    rcases lt_or_ge x (-4) with h₁|h₁
    · have hx : 16 ≤ x^2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hx (sq_nonneg x)]
    rcases le_or_gt x 0 with h₂|h₂
    · nlinarith [sq_nonneg (x^2)]
    by_cases ht : x ≤ 8
    · have hh := lt_of_not_ge fun he => h ⟨he,ht⟩
      nlinarith [sq_nonneg (x^2)]
    have hx : 64 ≤ x^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hx (sq_nonneg x)]

omit [Fintype α] in
theorem profile_avg (v : Finset α) (p a : ℝ) :
    avg p v (fun s => profile (a * ((s.card:ℝ)-v.card*p))) =
      a^2 * central v p 2 - (a^4/16) * central v p 4 - 1/8 := by
  have he := (central_exact v p).1
  have hh : avg p v (fun s => profile (a * ((s.card:ℝ)-v.card*p))) =
      a^2 * central v p 2 - (a^4/16)*central v p 4 + 4*a*central v p 1 -
      avg p v (fun _ => 1/8) := by
    rw [central,central,central,avg,avg,avg,avg,avg,mul_sum,mul_sum,mul_sum,
      ← sum_sub_distrib,← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by unfold profile; ring
  rw [hh,he,mul_zero,add_zero,avg_const]

omit [Fintype α] in
theorem profile_lower (v : Finset α) (hp : 0 ≤ p) (hu : p ≤ 1/2)
    (ht : 1 ≤ (v.card:ℝ)*p) {a : ℝ} (ha : a^2*(v.card*p) = 1) :
    1/8 ≤ avg p v (fun s => profile (a * ((s.card:ℝ)-v.card*p))) := by
  have h₂ : a^2 * central v p 2 = 1-p := by
    rw [(central_exact v p).2.1,← mul_assoc (v.card:ℝ) p,← mul_assoc,ha,one_mul]
  have h₄ : a^4 * central v p 4 ≤ 4 := by
    have he := fourth_bound v hp (by linarith)
    have hb := mul_le_mul_of_nonneg_left (show central v p 4 ≤ 4*((v.card:ℝ)*p)^2 by
      nlinarith only [ht,he]) (by positivity : 0 ≤ a^4)
    nlinarith only [hb,congrArg (fun x : ℝ => x^2) ha]
  rw [profile_avg]
  linarith only [h₂,h₄,hu]

omit [Fintype α] in
theorem band_bound (v : Finset α) (hp : 0 ≤ p) (hu : p ≤ 1/2)
    (ht : 1 ≤ (v.card:ℝ)*p) {a : ℝ} (ha : a^2*(v.card*p) = 1)
    {f : Finset α → ℝ} (hf : ∀ s ⊆ v, 0 ≤ f s) {b : ℝ} (hb : 0 ≤ b)
    (hs : ∀ s ⊆ v, 1/64 ≤ a * ((s.card:ℝ)-v.card*p) ∧
      a * ((s.card:ℝ)-v.card*p) ≤ 8 → b ≤ f s) :
    b ≤ 1024 * avg p v f := by
  let g := fun s : Finset α => profile (a*((s.card:ℝ)-v.card*p))
  have h : avg p v (fun s => b * g s) ≤ avg p v (fun s => 128 * f s) := by
    refine avg_mono hp (by linarith) fun s he => ?_
    refine (mul_le_mul_of_nonneg_left (profile_le _) hb).trans ?_
    split
    · rename_i hh; linarith only [hs s he hh]
    · linarith only [hf s he]
  have hm (r : ℝ) (u : Finset α → ℝ) :
      avg p v (fun s => r*u s) = r * avg p v u := by
    simp only [avg,mul_sum,mul_left_comm r]
  rw [hm,hm] at h
  have hl : 1/8 ≤ avg p v g := profile_lower v hp hu ht ha
  linarith only [h,mul_le_mul_of_nonneg_left hl hb]

end
end Conditioning.Bridges
