import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
/-! The rational jump calculation in Section 2 of the edge-law draft.
a and d are the two positive numerators, b = a+d. The zero summand
in the divisor series vanishes by the convention for division in ℝ. -/
namespace Conditioning.EdgeJump
open Real Filter Topology
noncomputable section

def arith (a b k : ℕ) : ℝ :=
  if a ∣ b*k then (a:ℝ)/b / (k:ℝ)^2 else 0

def loss (c : ℝ) (a b : ℕ) : ℝ :=
  c * ((c/b)^2 / (1+c/b)) / a

def ray (c : ℝ) (a b : ℕ) (v : ℕ × ℕ) : ℝ :=
  if v.2.Coprime v.1 ∧ b*v.2 = a*v.1 then loss c v.2 v.1 else 0

theorem floor_series (a b : ℕ) (ha : 0 < a) (h : a.Coprime b) :
    HasSum (arith a b) (((a:ℝ)/b / (a:ℝ)^2) * (π^2/6)) := by
  have hi : Function.Injective (fun k : ℕ => a*k) :=
    fun _ _ he => Nat.eq_of_mul_eq_mul_left ha he
  apply (hi.hasSum_iff (f := arith a b) (by
    intro k hk
    have hnd : ¬ a ∣ k := by
      rintro ⟨j, hj⟩
      exact hk ⟨j,hj.symm⟩
    simp [arith,h.dvd_mul_left,hnd])).mp
  refine (hasSum_zeta_two.mul_left ((a:ℝ)/b / (a:ℝ)^2)).congr_fun ?_
  intro k
  simp only [Function.comp_apply,arith,h.dvd_mul_left,dvd_mul_right,ite_true,
    Nat.cast_mul,mul_pow,div_eq_mul_inv,mul_inv_rev]
  ring

theorem ray_series (c : ℝ) (a b : ℕ) (hb : 0 < b) (h : a.Coprime b) :
    HasSum (ray c a b) (loss c a b) := by
  apply (hasSum_ite_eq (b,a) (loss c a b)).congr_fun
  rintro ⟨u,j⟩
  by_cases hc : j.Coprime u ∧ b*j = a*u
  · have he : j = a := Nat.dvd_antisymm
      (hc.1.dvd_of_dvd_mul_right (hc.2 ▸ dvd_mul_left j b : j ∣ a*u))
      (h.dvd_of_dvd_mul_left (hc.2.symm ▸ dvd_mul_right a u : a ∣ b*j))
    subst j
    have hu : u = b := Nat.eq_of_mul_eq_mul_left hb
      (by
        have h₁ := h.symm.dvd_of_dvd_mul_left (show b ∣ a*u by rw [← hc.2]; exact dvd_mul_right _ _)
        have h₂ := hc.1.symm.dvd_of_dvd_mul_right (show u ∣ b*a by rw [hc.2]; exact dvd_mul_left _ _)
        rw [Nat.dvd_antisymm h₂ h₁])
    subst u
    simp [ray,h,Nat.mul_comm]
  · have hn : (u,j) ≠ (b,a) := by
      intro he
      cases he
      exact hc ⟨h,Nat.mul_comm _ _⟩
    simp only [ray,if_neg hc,if_neg hn]

def jump (c : ℝ) (a d : ℕ) :=
  c^2*(6/π^2)*((∑' k, arith a (a+d) k) + ∑' k, arith d (a+d) k)
    - ((∑' v, ray c a (a+d) v) + ∑' v, ray c d (a+d) v)

theorem rational_jump {a d : ℕ} {c : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hc : 0 < c) (h : a.Coprime (a+d)) (g : d.Coprime (a+d)) :
    jump c a d = c^2 * ((a:ℝ)+d) / (((a:ℝ)+d+c)*a*d) := by
  have hb : 0 < a+d := by omega
  rw [jump,(floor_series _ _ ha h).tsum_eq,(floor_series _ _ hd g).tsum_eq,
    (ray_series c _ _ hb h).tsum_eq,(ray_series c _ _ hb g).tsum_eq]
  unfold loss
  push_cast
  have hpi := Real.pi_pos
  field_simp
  ring

theorem positive_jump {a d : ℕ} {c : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hc : 0 < c) (h : a.Coprime (a+d)) (g : d.Coprime (a+d)) :
    0 < jump c a d := by
  rw [rational_jump ha hd hc h g]
  positivity

/-- Sum of the right-minus-left difference quotients of individual terms.
In the application, smooth terms are included in the scalar remainder. -/
def aggregate (c : ℝ) (A B : ℝ → ℕ → ℝ)
    (R S : ℝ → ℕ × ℕ → ℝ) (smooth : ℝ → ℝ) (t : ℝ) :=
  smooth t + (c^2*(6/π^2)*((∑' k, A t k) + ∑' k, B t k)
    - ((∑' v, R t v) + ∑' v, S t v))

def controlled {ι : Type*} (f : ℝ → ι → ℝ) (g : ι → ℝ) : Prop :=
  (∀ i, Tendsto (fun t => f t i) (𝓝[>] (0:ℝ)) (𝓝 (g i))) ∧
    ∃ bound : ι → ℝ, Summable bound ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, ‖f t i‖ ≤ bound i

theorem sum_limit {ι : Type*} {f : ℝ → ι → ℝ} {g : ι → ℝ}
    (h : controlled f g) :
    Tendsto (fun t => ∑' i, f t i) (𝓝[>] (0:ℝ)) (𝓝 (∑' i, g i)) := by
  obtain ⟨hp, b, hb, hq⟩ := h
  exact tendsto_tsum_of_dominated_convergence hb hp hq

theorem aggregate_limit {a d : ℕ} {c : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hc : 0 < c) (h : a.Coprime (a+d)) (g : d.Coprime (a+d))
    {A B : ℝ → ℕ → ℝ} {R S : ℝ → ℕ × ℕ → ℝ} {smooth : ℝ → ℝ}
    (hA : controlled A (arith a (a+d))) (hB : controlled B (arith d (a+d)))
    (hR : controlled R (ray c a (a+d))) (hS : controlled S (ray c d (a+d)))
    (h0 : Tendsto smooth (𝓝[>] (0:ℝ)) (𝓝 0)) :
    Tendsto (aggregate c A B R S smooth) (𝓝[>] (0:ℝ))
      (𝓝 (c^2 * ((a:ℝ)+d) / (((a:ℝ)+d+c)*a*d))) := by
  rw [← rational_jump ha hd hc h g]
  have ht := h0.add ((((sum_limit hA).add (sum_limit hB)).const_mul (c^2*(6/π^2))).sub
    ((sum_limit hR).add (sum_limit hS)))
  rw [zero_add] at ht
  exact ht

/-- A differentiable function has zero symmetric second difference
after division by t. This excludes differentiability at the jump. -/
theorem no_common_slope {f : ℝ → ℝ} {y J : ℝ} (hj : 0 < J)
    (hlim : Tendsto (fun t => (f (y+t)-f y)/t - (f y-f (y-t))/t)
      (𝓝[>] (0:ℝ)) (𝓝 J)) :
    ¬ ∃ m : ℝ, Tendsto (fun t => (f (y+t)-f y)/t) (𝓝[>] (0:ℝ)) (𝓝 m) ∧
      Tendsto (fun t => (f y-f (y-t))/t) (𝓝[>] (0:ℝ)) (𝓝 m) := by
  rintro ⟨m, h₁, h₂⟩
  have he : J = m - m := tendsto_nhds_unique hlim (h₁.sub h₂)
  linarith

/-- If U peaks at x, a nearby upward kink of a semiconvex
approximation V forces a quantitative minimum distance. H is the
height of the kink in the derivative, K the curvature allowance,
and B the Lipschitz constant of U - V. -/
theorem peak_avoidance (U V : ℝ → ℝ) (x r H K B : ℝ)
    (hne : r ≠ x) (hB : 0 ≤ B)
    (hp : ∀ y, |y-x| ≤ 2*|r-x| → U y ≤ U x)
    (ht : ∀ y, |y-x| ≤ 2*|r-x| →
      |(U y - V y) - (U x - V x)| ≤ B*|y-x|)
    (hm : let g := fun y => V y + K*y^2/2 - H*max (y-r) 0
          2*g x ≤ g (x+2*|r-x|) + g (x-2*|r-x|)) :
    H ≤ 4*K*|r-x| + 4*B := by
  let d := |r-x|
  have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hv (y : ℝ) (hy : |y-x| ≤ 2*d) : V y ≤ V x + B*(2*d) := by
    have hl := (abs_le.mp (ht y hy)).1
    linarith [hp y hy, mul_le_mul_of_nonneg_left hy hB]
  have h1 := hv (x+2*d) (by rw [add_sub_cancel_left,abs_of_pos (by positivity)])
  have h2 := hv (x-2*d) (by
    rw [show x-2*d-x = -(2*d) by ring,abs_neg,abs_of_pos (by positivity)])
  have he : max (x+2*d-r) 0 + max (x-2*d-r) 0 - 2*max (x-r) 0 = d := by
    rcases le_total x r with h|h
    · have he : d = r-x := abs_of_nonneg (by linarith)
      rw [max_eq_left (by linarith),max_eq_right (by linarith),max_eq_right (by linarith)]
      linarith
    · have he : d = x-r := by unfold d; rw [abs_of_nonpos (by linarith)]; ring
      rw [max_eq_left (by linarith),max_eq_right (by linarith),max_eq_left (by linarith)]
      linarith
  apply le_of_mul_le_mul_right _ hd
  dsimp only at hm
  change H*d ≤ (4*K*d + 4*B)*d
  have he' := congrArg (fun z => H*z) he
  dsimp only at he'
  change 2*(V x + K*x^2/2 - H*max (x-r) 0) ≤
    V (x+2*d) + K*(x+2*d)^2/2 - H*max (x+2*d-r) 0 +
    (V (x-2*d) + K*(x-2*d)^2/2 - H*max (x-2*d-r) 0) at hm
  linarith only [hm,he',h1,h2]

end
end Conditioning.EdgeJump
