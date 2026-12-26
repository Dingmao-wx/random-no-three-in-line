import SlopeLower

/-! A polynomial envelope in scaled depth, with two short exceptional tangential intervals. -/
namespace Conditioning.Square
open Finset Real Filter Topology RandomGrid
noncomputable section

variable {n a b : ℕ} {t l c d C : ℝ}

def iterLog (n : ℕ) := log (log (n:ℝ))

structure DeepGrid (n : ℕ) : Prop where
  size : 3 ≤ n
  large : 16 ≤ log (n:ℝ)
  iter : 2048 ≤ iterLog n
  slow : iterLog n ≤ log (n:ℝ)/4
  slower : log (iterLog n) ≤ iterLog n/16

theorem deep_eventually : ∀ᶠ n : ℕ in atTop, DeepGrid n := by
  have h : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hh : Tendsto iterLog atTop atTop := tendsto_log_atTop.comp h
  filter_upwards [eventually_ge_atTop 3,h.eventually_ge_atTop 16,hh.eventually_ge_atTop 2048,
    (log_small h).eventually_lt_const (by norm_num : (0:ℝ) < 1/4),
    (log_small hh).eventually_lt_const (by norm_num : (0:ℝ) < 1/16)] with n hn h₁ h₂ h₃ h₄
  rw [div_lt_iff₀ (by linarith : 0 < log (n:ℝ))] at h₃
  rw [div_lt_iff₀ (by linarith : 0 < iterLog n)] at h₄
  exact ⟨hn,h₁,h₂,by unfold iterLog; linarith,by linarith⟩

theorem DeepGrid.width (hg : DeepGrid n) : 0 < widthScale n :=
  mul_pos (by linarith [hg.large]) (show 0 < iterLog n by linarith [hg.iter])

theorem depth_positive (ht : 1 ≤ depthScale n a) : 0 < a := by
  by_contra! hz
  norm_num [depthScale,show a = 0 by omega] at ht

theorem log_scaled (hg : DeepGrid n) (ht : 1 ≤ depthScale n a) :
    log (depthScale n a) = log (a:ℝ) + (iterLog n + log (iterLog n)) - log (n:ℝ) := by
  have hn := hg.size
  have ha := depth_positive ht
  have h₁ : 0 < log (n:ℝ) := by linarith [hg.large]
  have h₂ : 0 < iterLog n := by linarith [hg.iter]
  rw [depthScale,log_div (mul_pos (by positivity) hg.width).ne' (by positivity),
    log_mul (by positivity) hg.width.ne',widthScale,
    log_mul h₁.ne' (show log (log (n:ℝ)) ≠ 0 from h₂.ne')]
  rfl

theorem log_base (hg : DeepGrid n) (ht : 1 ≤ depthScale n a) :
    log (n:ℝ)/2 ≤ log (a:ℝ) := by
  linarith [log_scaled hg ht,Real.log_nonneg ht,hg.slow,hg.slower,hg.large]

theorem log_steep (hg : DeepGrid n) (ht : 1 ≤ depthScale n a)
    (hu : depthScale n a ≤ (iterLog n)^2) (hab : a ≤ b)
    (hb : (n:ℝ) ≤ b*(depthScale n a)^2) :
    iterLog n/2 ≤ log (↑(b/a:ℕ):ℝ) := by
  have hn : 0 < n := by linarith [hg.size]
  have ha := depth_positive ht
  have hp := ha.trans_le hab
  have hk := Nat.div_pos hab ha
  have h₁ : 0 < iterLog n := by linarith [hg.iter]
  have h₂ : 0 < depthScale n a := by linarith
  have h₃ := log_le_log h₂ hu
  rw [log_pow] at h₃
  have h₄ := log_le_log (by positivity) hb
  rw [log_mul (by positivity) (by positivity),log_pow] at h₄
  have h₅ : (b:ℝ) ≤ (a:ℝ)*(2*↑(b/a:ℕ)) := by
    exact_mod_cast (Nat.lt_mul_div_succ b ha).le.trans
      (Nat.mul_le_mul_left a (show b/a+1 ≤ 2*(b/a) by omega))
  have h₆ := log_le_log (by positivity) h₅
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at h₆
  norm_num at h₃ h₄
  linarith [log_scaled hg ht,hg.slower,hg.iter,Real.log_le_self (by norm_num : (0:ℝ) ≤ 2),
    Real.log_nonneg (show 1 ≤ iterLog n by linarith [hg.iter])]

theorem depth_square (hg : DeepGrid n) {x : Point n} (hx : nearLeft x)
    (ht : 1 ≤ depthScale n x.1.val)
    (hb : (n:ℝ) ≤ along x * (depthScale n x.1.val)^2) :
    depthScale n x.1.val ≤ (192*(crossPairs x:ℝ)/(n:ℝ)^2)^2 := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by linarith [hg.size])
  have ha := depth_positive ht
  have hl := log_base hg ht
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := near_distances hx hg.size
  have hh : 0 < iterLog n := by linarith [hg.iter]
  rcases le_total (depthScale n x.1.val) (iterLog n ^ 2) with hu|hu
  · have hk := log_steep hg ht hu h₁ hb
    have hs := (slope_enhanced ha h₁ h₂ h₃ h₄ h₅ hg.large hl hg.iter hk).trans (cross_dominates x)
    have hm : depthScale n x.1.val ≤ 192*(crossPairs x:ℝ)/(n:ℝ)^2 := by
      rw [depthScale,div_le_div_iff₀ hn (by positivity)]
      rw [show widthScale n = log (n:ℝ) * iterLog n from rfl]
      linarith [mul_le_mul_of_nonneg_right hs hn.le]
    exact (show depthScale n x.1.val ≤ depthScale n x.1.val ^ 2 by nlinarith).trans
      (pow_le_pow_left₀ (by linarith) hm 2)
  · have hs := (slope_baseline ha h₁ h₂ h₃ h₄ h₅ hg.large hl).trans (cross_dominates x)
    have hm : depthScale n x.1.val ≤ 192*(crossPairs x:ℝ)/(n:ℝ)^2 * iterLog n := by
      rw [depthScale,div_mul_eq_mul_div,div_le_div_iff₀ hn (by positivity)]
      rw [show widthScale n = log (n:ℝ) * iterLog n from rfl]
      linarith [mul_le_mul_of_nonneg_right hs (mul_pos hn hh).le]
    have hv := pow_le_pow_left₀ (by linarith : 0 ≤ depthScale n x.1.val) hm 2
    rw [mul_pow] at hv
    have hw := mul_le_mul_of_nonneg_left hu (sq_nonneg (192*(crossPairs x:ℝ)/(n:ℝ)^2))
    exact le_of_mul_le_mul_right (by rw [← sq]; exact hv.trans hw)
      (by linarith : 0 < depthScale n x.1.val)

def decayCost (c : ℝ) := 24 * (192/c^2)^4

theorem exp_decay {z : ℝ} (hc : 0 < c) (ht : 0 ≤ t) (hz : 0 ≤ z)
    (he : t ≤ (192/c^2*z)^2) :
    Real.exp (-z) * t^2 ≤ decayCost c := by
  have h := pow_div_factorial_le_exp z hz 4
  norm_num [Nat.factorial] at h
  have hh : z^4 ≤ 24 * Real.exp z := by linarith
  have hs := pow_le_pow_left₀ ht he 2
  rw [← pow_mul,show 2*2 = 4 by rfl,mul_pow] at hs
  rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),decayCost]
  linarith [mul_le_mul_of_nonneg_left hh (show (0:ℝ) ≤ (192/c^2)^4 by positivity)]

theorem regular_decay (hg : DeepGrid n) {x : Point n} (hx : nearLeft x)
    (ht : 1 ≤ depthScale n x.1.val)
    (hb : (n:ℝ) ≤ along x * (depthScale n x.1.val)^2)
    (hc : 0 < c) (hd : c ≤ d) (hC : d ≤ C) (hu : d/n ≤ 1/2) :
    |siteScale d x| * (depthScale n x.1.val)^2 ≤ scaleBound C * decayCost c := by
  have he : 192*(crossPairs x:ℝ)/(n:ℝ)^2 ≤ 192/c^2*((d/n)^2 * crossPairs x) := by
    calc
      _ = 192/c^2*((c/n)^2 * crossPairs x) := by
        have hn : 0 < n := by linarith [hg.size]
        field_simp
        ring
      _ ≤ _ := by
        gcongr
  have hz := exp_decay hc (by linarith : 0 ≤ depthScale n x.1.val)
    (by positivity) ((depth_square hg hx ht hb).trans (pow_le_pow_left₀ (by positivity) he 2))
  refine (mul_le_mul_of_nonneg_right (siteScale_bound x (hc.le.trans hd) hC hu)
    (sq_nonneg _)).trans ?_
  rw [mul_assoc,neg_mul]
  exact mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le

end
end Conditioning.Square
