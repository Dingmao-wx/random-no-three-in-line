import SliceScale

/-! Numerical bounds for the amplification and the two displacement cutoffs. -/
namespace Conditioning.Bridges
open Filter Topology
open Finset Real Decouple Stein Slices Square RandomGrid
noncomputable section
open scoped Classical
variable {n K m : ℕ} {p : ℝ}
variable {c C d a b : ℝ} {U : Regions n} {R : Finset (Point n)}
variable {f : ℕ → List ℕ → ℝ}
variable {s S k B : ℕ} {δ A : ℝ}
variable {Y X : ℝ}

theorem amplify_bound {L μ ν W D : ℝ} (hμ : 0 < μ) (hν : ν ≤ μ)
    (hD : 2 ≤ D) (h : μ*D ≤ L) (hA : 0 ≤ A) (ha : 100000 ≤ A*√D)
    (hw : W ≤ 50000*√L) :
    √ν * max 0 (W / (L-μ)) ≤ A := by
  have hg : 2*μ ≤ L := by nlinarith
  have hx : 0 < L-μ := by linarith
  rw [mul_max_of_nonneg _ _ (Real.sqrt_nonneg _),mul_zero]
  refine max_le hA ?_
  rw [← mul_div_assoc,div_le_iff₀ hx]
  have hh : 100000*√μ ≤ A*√L := by
    refine (mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg μ)).trans ?_
    rw [mul_assoc,← Real.sqrt_mul (by linarith : 0 ≤ D),mul_comm D]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) hA
  have hy := mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg L)
  rw [mul_assoc A,Real.mul_self_sqrt (by linarith : 0 ≤ L)] at hy
  refine (mul_le_mul_of_nonneg_left hw (Real.sqrt_nonneg ν)).trans ?_
  refine (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hν) (by positivity : 0 ≤ 50000*√L)).trans ?_
  linarith only [hy,mul_le_mul_of_nonneg_left hg hA]

theorem link_bound {α : Type*} [DecidableEq α] [Fintype α] {w u : Score α}
    (hw : sourceCost w m p ≤ δ*√(w.total p) ∧ targetCost w m p ≤ 20000*√(w.total p))
    (hu : sourceCost u m p ≤ δ*√(u.total p) ∧ targetCost u m p ≤ 20000*√(u.total p))
    (h1 : δ ≤ 1) (h : u.total p ≤ w.total p) :
    linkCost w u m p ≤ 50000*√(w.total p) := by
  unfold linkCost
  linarith only [hw.1,hw.2,hu.1,hu.2,Real.sqrt_le_sqrt h,
    mul_le_of_le_one_left (Real.sqrt_nonneg (w.total p)) h1,
    mul_le_of_le_one_left (Real.sqrt_nonneg (u.total p)) h1,Real.sqrt_nonneg (w.total p)]

theorem second_scaled {α : Type*} [DecidableEq α] [Fintype α] (w : Score α)
    (h : 1 ≤ w.total p) (hv : w.spread p ≤ w.total p * (δ/4096)^2)
    (hδ : 0 < δ) (h1 : δ ≤ 1) :
    secondBudget w p ≤ 3*(w.total p)^2 := by
  have hh := hv.trans (mul_le_of_le_one_right (by linarith : 0 ≤ w.total p)
    (by nlinarith : (δ/4096)^2 ≤ 1))
  unfold secondBudget
  nlinarith

set_option maxHeartbeats 600000 in
theorem cutoff_bound {L G J H q x N T : ℝ} (hn : 0 < N) (hl : 0 < L) (hg : L ≤ 2*G)
    (hJ : 0 ≤ J) (hC : 0 < C) (hq : 0 ≤ q) (hr : q ≤ 2*C/N)
    (hH : H ≤ C*N*(3*L^2)) (hT : 0 < T) (hY : 0 < Y) (hX : 0 ≤ X)
    (hx : x*T^2 ≤ N*X) (hδ : 4*C*J*(X*Y + 82944*C/Y) ≤ δ^2) :
    q * (J * (x*(L*T*Y) + 27648*H/(L*T*Y))) / G * T ≤ δ^2 := by
  have hG : 0 < G := by linarith
  have hu : (x*(L*T*Y) + 27648*H/(L*T*Y))*T ≤ N*L*(X*Y+82944*C/Y) := by
    rw [add_mul,mul_add (N*L)]
    apply add_le_add
    · linarith only [mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ L*Y)]
    · calc
        _ ≤ (27648*(C*N*(3*L^2))/(L*T*Y))*T := by gcongr
        _ = _ := by field_simp; ring
  rw [div_mul_eq_mul_div,div_le_iff₀ hG]
  calc
    _ = q*(J*((x*(L*T*Y) + 27648*H/(L*T*Y))*T)) := by ring
    _ ≤ q*(J*(N*L*(X*Y+82944*C/Y))) := by gcongr
    _ ≤ 2*C/N*(J*(N*(2*G)*(X*Y+82944*C/Y))) := by gcongr
    _ = 4*C*J*(X*Y + 82944*C/Y)*G := by field_simp; ring
    _ ≤ _ := by gcongr

end
end Conditioning.Bridges
