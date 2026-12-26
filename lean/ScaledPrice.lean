import FixedOptimum

/-! A dimension-dependent estimate with no minimum regional mean. -/
namespace Conditioning.Bridges
open Finset Real Decouple Stein Slices Square RandomGrid
noncomputable section
open scoped Classical
variable {n K m : ℕ} {p : ℝ}
variable {c C d a b : ℝ} {U : Regions n} {R : Finset (Point n)}
variable {f : ℕ → List ℕ → ℝ}

variable {s S k B : ℕ} {δ A x u v z : ℝ}

def localWidth (δ x : ℝ) := max 1 ⌊δ*x⌋₊

theorem local_width (hx : 0 ≤ x) (hδ : δ ≤ 1) (h : x ≤ (B:ℝ)^k) (hB : 0 < B) :
    0 < localWidth δ x ∧ localWidth δ x ≤ B^k := by
  refine ⟨lt_of_lt_of_le zero_lt_one (le_max_left ..), max_le (show 1 ≤ B^k by exact Nat.one_le_iff_ne_zero.mpr (by positivity)) ?_⟩
  by_cases hh : 0 ≤ δ*x
  · have ht := (Nat.floor_le hh).trans ((mul_le_of_le_one_left hx hδ).trans h)
    exact_mod_cast ht
  rw [Nat.floor_of_nonpos (le_of_not_ge hh)]
  exact Nat.zero_le _

theorem factor_mono (hs : s ≤ S) (k : ℕ) : factor s k ≤ factor S k := by
  induction k with
  | zero => simp [factor]
  | succ k ih =>
    rw [factor,factor]
    have := factor_nn S k
    have := factor_nn s k
    gcongr

def unitLoss (S k : ℕ) (A δ : ℝ) :=
  2*((S+1:ℝ)*(factor S k * ((1+S+20000*S:ℝ)*δ+8*δ))) +
    (6*(A+S*δ)+48*δ+6*(S+1:ℝ)*δ)

theorem unit_loss_nn (S k : ℕ) (hA : 0 ≤ A) (hδ : 0 ≤ δ) : 0 ≤ unitLoss S k A δ := by
  have := factor_nn S k
  unfold unitLoss
  positivity

theorem wide_window (h : 2 ≤ δ*x) :
    δ*x/2 ≤ (localWidth δ x : ℝ) ∧ (localWidth δ x : ℝ) ≤ δ*x := by
  have he : 1 ≤ ⌊δ*x⌋₊ := Nat.le_floor (by push_cast; linarith)
  rw [localWidth,max_eq_right he]
  exact ⟨by linarith [Nat.lt_floor_add_one (δ*x)],Nat.floor_le (by linarith)⟩

def channelLoss (S k t : ℕ) (A δ : ℝ) :=
  2*((S+1:ℝ)*(factor S k * ((1+t+20000*t:ℝ)*δ+8*δ))) +
    (6*(A+t*δ)+48*δ+6*(S+1:ℝ)*δ)

theorem channel_mono {J : ℕ} {A' : ℝ} (h : J ≤ S) (ha : A' ≤ A) (hd : 0 ≤ δ) :
    channelLoss S k J A' δ ≤ unitLoss S k A δ := by
  have := factor_nn S k
  unfold channelLoss unitLoss
  gcongr

set_option maxHeartbeats 800000 in
theorem scale_channels {J : ℕ} (hx : 0 < x) (hs : s ≤ S) (hB : 0 < B) (k : ℕ)
    (hδ : 0 < δ) (h1 : δ ≤ 1) (hA : A ≤ 1)
    (ha : x*a ≤ A) (hu : x*u ≤ J*δ) (hv : x*v ≤ J*20000)
    (hb : b ≤ δ^2) (hz : z*B ≤ δ^2) :
    min (directPrice a b z u (x^2))
      (smoothPrice s (localWidth δ x) B k a b z u v (x^2)) ≤ channelLoss S k J A δ := by
  have hb' : z ≤ δ^2 := by
    by_cases h : 0 ≤ z
    · exact (le_mul_of_one_le_right h (by exact_mod_cast hB : (1:ℝ) ≤ B)).trans hz
    exact (le_of_not_ge h).trans (sq_nonneg _)
  have hsum : b+z ≤ 2*δ^2 := by linarith only [hb,hb']
  have hcommon : x^2*(a+u)*(6/√(x^2)) ≤ 6*(A+J*δ) := by
    rw [Real.sqrt_sq hx.le]
    calc
      _ = 6*(x*a+x*u) := by field_simp; ring
      _ ≤ _ := by linarith only [ha,hu]
  have hfac := factor_nn S k
  have he : 0 ≤ 2*((S+1:ℝ)*(factor S k * ((1+J+20000*J:ℝ)*δ+8*δ))) := by positivity
  rcases lt_or_ge (δ*x) 2 with ht|ht
  · apply min_le_of_left_le
    have hsmall : x^2*(b+z)*(2*(6/√(x^2))) ≤ 48*δ := by
      rw [Real.sqrt_sq hx.le]
      calc
        _ = 12*x*(b+z) := by field_simp; ring
        _ ≤ 12*x*(2*δ^2) := by gcongr
        _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right ht.le hδ.le]
    unfold directPrice channelLoss
    linarith only [he,hcommon,hsmall,show 0 ≤ 6*((S:ℝ)+1)*δ by positivity]
  apply min_le_of_right_le
  let t := localWidth δ x
  obtain ⟨hlo,hhi⟩ := wide_window ht
  have ht' : 0 < (t:ℝ) := lt_of_lt_of_le (by positivity : 0 < δ*x/2) hlo
  have hwide : x^2*(b+z)*(2*(6/√(x^2))/t) ≤ 48*δ := by
    rw [Real.sqrt_sq hx.le]
    calc
      _ = 12*x*(b+z)/t := by field_simp; ring
      _ ≤ _ := by
        apply (div_le_iff₀ ht').mpr
        linarith only [mul_le_mul_of_nonneg_left hsum hx.le,mul_le_mul_of_nonneg_left hlo hδ.le]
  have hshift : (s+1:ℝ)*(t*(6/√(x^2))) ≤ 6*(S+1:ℝ)*δ := by
    rw [Real.sqrt_sq hx.le]
    calc
      _ ≤ (S+1:ℝ)*((δ*x)*(6/x)) := by gcongr
      _ = _ := by field_simp; ring
  have hd : (a+u+v)*t ≤ (1+J+20000*J:ℝ)*δ := by
    have hh : x*(a+u+v) ≤ (1+J+20000*J:ℝ) := by
      linarith only [ha,hu,hv,hA,mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) J) h1]
    apply le_of_mul_le_mul_left _ hx
    rw [← mul_assoc]
    exact (mul_le_mul hh hhi ht'.le (by positivity)).trans_eq (by ring)
  have hu' : (a+u+v)*t+2*(2*b)+2*(2*z)*B ≤ (1+J+20000*J:ℝ)*δ+8*δ := by
    linarith only [hd,hb,hz,show δ^2 ≤ δ by nlinarith]
  have hl : 2*((s+1:ℝ)*(factor s k * ((a+u+v)*t+2*(2*b)+2*(2*z)*B))) ≤
      2*((S+1:ℝ)*(factor S k * ((1+J+20000*J:ℝ)*δ+8*δ))) := by
    have hf := factor_mono hs k
    have := factor_nn s k
    calc
      _ ≤ 2*((s+1:ℝ)*(factor s k * ((1+J+20000*J:ℝ)*δ+8*δ))) := by gcongr
      _ ≤ _ := by gcongr
  exact add_le_add hl (add_le_add (add_le_add hcommon hwide) hshift)

theorem scale_price (hx : 0 < x) (hs : s ≤ S) (hB : 0 < B) (k : ℕ)
    (hδ : 0 < δ) (h1 : δ ≤ 1) (hA : A ≤ 1)
    (ha : x*a ≤ A) (hu : x*u ≤ S*δ) (hv : x*v ≤ S*20000)
    (hb : b ≤ δ^2) (hz : z*B ≤ δ^2) :
    min (directPrice a b z u (x^2))
      (smoothPrice s (localWidth δ x) B k a b z u v (x^2)) ≤ unitLoss S k A δ :=
  scale_channels hx hs hB k hδ h1 hA ha hu hv hb hz

end
end Conditioning.Bridges
