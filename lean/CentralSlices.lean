import SliceBand
import BirthRate

/-! Transfer any observable with a predictable response to thinning. -/
namespace Conditioning.Bridges
open Finset Real Decouple Stein Slices
noncomputable section
variable {α : Type*} [DecidableEq α] [Fintype α] {p : ℝ}

open Arrival
variable {j m : ℕ} {f : Finset α → ℝ}
def center (α : Type*) [Fintype α] (p : ℝ) := (Fintype.card α:ℝ)*p

structure Central (α : Type*) [Fintype α] (p : ℝ) (m : ℕ) : Prop where
  hp : 0 ≤ p
  hu : p ≤ 1/2
  large : 16384 ≤ center α p
  lo : center α p - 2 ≤ m
  hi : (m:ℝ) ≤ center α p
  valid : m ≤ Fintype.card α

omit [DecidableEq α] in
theorem slice_nn (hf : ∀ s, 0 ≤ f s) (m : ℕ) : 0 ≤ slice univ m f :=
  div_nonneg (sum_nonneg fun s _ => hf s) (Nat.cast_nonneg _)

theorem low_band (h : Central α p m) (hf : ∀ s, 0 ≤ f s) {b : ℝ} (hb : 0 ≤ b)
    (hl : ∀ j : ℕ, center α p / 2 ≤ j → j ≤ m → b ≤ slice univ j f) :
    b ≤ 1024 * avg p univ f := by
  let q := center α p
  have hq : 16384 ≤ q := h.large
  have hpos : 0 < q := by linarith
  have hr : 128 ≤ √q := by
    have hh := Real.sqrt_le_sqrt hq
    rw [show √(16384:ℝ) = 128 by
      convert Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 128) using 2; norm_num] at hh
    exact hh
  have hq' : (↑(univ : Finset α).card:ℝ)*p = q := by rw [card_univ]; rfl
  rw [← avg_slice]
  refine band_bound univ h.hp h.hu (by rw [hq']; linarith)
    (a := -(√q)⁻¹) (by rw [hq',neg_sq,inv_pow,Real.sq_sqrt hpos.le,inv_mul_cancel₀ hpos.ne'])
    (fun s _ => slice_nn hf _) hb ?_
  intro s _ hs
  rw [hq',neg_mul,← mul_neg,← div_eq_inv_mul,le_div_iff₀ (by positivity),
    div_le_iff₀ (by positivity)] at hs
  apply hl
  · change q/2 ≤ _
    nlinarith only [hs.2,hr,Real.sq_sqrt hpos.le]
  · have hm : q-2 ≤ m := h.lo
    exact_mod_cast (show (s.card:ℝ) ≤ m by linarith only [hs.1,hr,hm])

theorem high_band (h : Central α p m) (hf : ∀ s, 0 ≤ f s) {b : ℝ} (hb : 0 ≤ b)
    (hl : ∀ j : ℕ, m ≤ j → j ≤ Fintype.card α → b ≤ slice univ j f) :
    b ≤ 1024 * avg p univ f := by
  let q := center α p
  have hq : 16384 ≤ q := h.large
  have hpos : 0 < q := by linarith
  have hq' : (↑(univ : Finset α).card:ℝ)*p = q := by rw [card_univ]; rfl
  rw [← avg_slice]
  refine band_bound univ h.hp h.hu (by rw [hq']; linarith)
    (a := (√q)⁻¹) (by rw [hq',inv_pow,Real.sq_sqrt hpos.le,inv_mul_cancel₀ hpos.ne'])
    (fun s _ => slice_nn hf _) hb ?_
  intro s hs hh
  have h₁ := hh.1
  rw [hq',← div_eq_inv_mul,le_div_iff₀ (by positivity)] at h₁
  have hm : (m:ℝ) ≤ q := h.hi
  exact hl _ (by exact_mod_cast (show (m:ℝ) ≤ s.card by
    linarith only [hm,h₁,Real.sqrt_nonneg q])) (by simpa using card_le_card hs)

theorem down_slice (h : Central α p m) (hf : ∀ s, 0 ≤ f s) (ha : Antitone f) :
    slice univ m f ≤ 1024 * avg p univ f := by
  apply low_band h hf (slice_nn hf _)
  intro j _ hj
  rw [← prefix_average h.valid,← prefix_average (hj.trans h.valid)]
  exact expect_mono fun σ => ha (prefix_mono σ hj)

theorem up_slice (h : Central α p m) (hf : ∀ s, 0 ≤ f s) (ha : Monotone f) :
    slice univ m f ≤ 1024 * avg p univ f := by
  apply high_band h hf (slice_nn hf _)
  intro j hj hv
  rw [← prefix_average h.valid,← prefix_average hv]
  exact expect_mono fun σ => ha (prefix_mono σ hj)

theorem deletion_slice (h : Central α p m) (hf : Deletion f) :
    slice univ m f ≤ 2048 * avg p univ f := by
  have hv : m ≤ (univ : Finset α).card := by rw [card_univ]; exact h.valid
  have he : slice univ m f / 2 ≤ 1024 * avg p univ f := by
    apply low_band h hf.nn (div_nonneg (slice_nn hf.nn m) (by norm_num))
    intro j hj hm
    have hh := hf.compare hm hv
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < m by linarith [h.large,h.lo])
    nlinarith only [hh,mul_le_mul_of_nonneg_right
      (show (m:ℝ)/2 ≤ j by linarith [h.hi]) (slice_nn hf.nn m)]
  linarith

end
end Conditioning.Bridges
