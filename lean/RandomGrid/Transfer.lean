import RandomGrid.Slack
import RandomGrid.MaskTail

/-! Amplification in the independent grid model. Superexponential bounds
use exponential inequalities, so empty exceptional events are allowed. -/
namespace RandomGrid.Coupling
open Real Filter Topology Finset
noncomputable section

def grid (n : ℕ) : Finset (Point n) := univ
def sizeLimit (n : ℕ) (p : ℝ) : ℕ := ⌊2 * (grid n).card * p⌋₊

variable {m d p q : ℕ → ℝ} {j k : ℕ → ℕ} {x y c a b : ℝ}

theorem size_limit_estimate (hm : Tendsto m atTop atTop) (hd : Tendsto d atTop atTop)
    (hj : Tendsto (fun n => (j n : ℝ) / m n) atTop (𝓝 y))
    (hq : ∀ᶠ n in atTop, q n ∈ Set.Icc (0:ℝ) 1)
    (hN : ∀ᶠ n in atTop, (grid n).card * q n ≤ m n * exp (d n))
    (k : ℕ → ℕ) :
    ∀ᶠ n in atTop, ((sizeLimit n (q n) + (j n - k n) : ℕ) : ℝ) ≤
      (3+|y|) * m n * exp (d n) := by
  filter_upwards [hm.eventually_gt_atTop 0, hd.eventually_gt_atTop 0,
    hj.eventually_lt_const (show y < 1+|y| by linarith [le_abs_self y]), hq, hN]
    with n hmn hdn hjn hqn hn
  have h₁ : (sizeLimit n (q n) : ℝ) ≤ 2 * (grid n).card * q n :=
    Nat.floor_le (mul_nonneg (by positivity) hqn.1)
  have h₂ : ((j n-k n : ℕ) : ℝ) ≤ j n := by exact_mod_cast Nat.sub_le (j n) (k n)
  have h₃ : (j n : ℝ) < (1+|y|)*m n := (div_lt_iff₀ hmn).mp hjn
  have h₄ := mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr hdn.le)
    (show 0 ≤ (1+|y|)*m n by positivity)
  rw [Nat.cast_add]
  linarith

theorem double_exp_bound {K v : ℝ} (hv : 1 ≤ v) :
    exp (-((K+1)*v)) + exp (-((K+1)*v)) ≤ exp (-(K*v)) := by
  have he : 2 ≤ exp v := by linarith [add_one_le_exp v]
  rw [← two_mul, show -(K*v) = v + -((K+1)*v) by ring, exp_add]
  exact mul_le_mul_of_nonneg_right he (exp_pos _).le

/-- §5, counting below the threshold. A layer j in the thinner grid with
exp(-o(md)) probability yields an exponentially large layer k in the
denser grid outside an event of probability smaller than exp(-K md)
for every fixed K. The rate loss can approach y-x. -/
theorem transfer_counts (hm : Tendsto m atTop atTop) (hd : Tendsto d atTop atTop)
    (hj : Tendsto (fun n => (j n : ℝ) / m n) atTop (𝓝 y))
    (hk : Tendsto (fun n => (k n : ℝ) / m n) atTop (𝓝 x))
    (hxy : x < y) (hc : 0 < c)
    (hp : ∀ᶠ n in atTop, p n ∈ Set.Icc (0:ℝ) 1)
    (hq : ∀ᶠ n in atTop, q n ∈ Set.Icc (0:ℝ) 1)
    (hsep : ∀ᶠ n in atTop, exp (2*(c*d n))*p n ≤ q n)
    (hN : ∀ᶠ n in atTop, (grid n).card * q n ≤ m n * exp (d n))
    (hfast : Tendsto (fun n => (grid n).card * q n / (m n * d n)) atTop atTop)
    (hab : b + (y-x) < a)
    (hA : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      exp (-(δ * (m n * d n))) ≤ prob (grid n) (p n)
        (fun R => exp (a * (m n * d n)) ≤ (Z R (j n) : ℝ))) (K : ℝ) :
    ∀ᶠ n in atTop,
      prob (grid n) (q n) (fun R => (Z R (k n) : ℝ) < exp (b * (m n*d n))) <
        exp (-(K * (m n*d n))) := by
  have hm' := hm.eventually_gt_atTop 0
  have hn := size_limit_estimate hm hd hj hq hN k
  have hmul := multiplicity_slack hm' hd hj hk hxy hn hab
  have hsl := coupling_slack hm' hd hj hk hxy hc (K+1)
  have hδ : 0 < (y-x)*c/8 := by have := sub_pos.mpr hxy; positivity
  filter_upwards [hp, hq, hsep, hmul, hsl, hA _ hδ, hm', hk.eventually_lt hj hxy,
    (hm.atTop_mul_atTop₀ hd).eventually_ge_atTop 1, hfast.eventually_ge_atTop (4*(K+1))]
    with n hpn hqn hdens hgap hslack ha hmn hlt hv hfastn
  have hv' : 1 ≤ m n*d n := hv
  have hjk : k n ≤ j n := by
    have he : (k n : ℝ) < j n := (div_lt_div_iff_of_pos_right hmn).mp hlt
    exact_mod_cast he.le
  have hcost : (y-x)*c/8 * (m n*d n) / (c*d n-1) +
      3 * exp (-(c*d n)) * ((K+1) * (m n*d n)) ≤ ((j n-k n : ℕ) : ℝ) := by
    rw [Nat.cast_sub hjk]; linarith [hslack.2]
  let B := fun Y : Finset (Point n) => (Z Y (k n) : ℝ) < exp (b * (m n*d n))
  have hB := amplify_count (grid n) hpn hqn hslack.1 hdens
    (fun X => exp (a * (m n * d n)) ≤ (Z X (j n) : ℝ))
    (fun Y => (Y.card : ℝ) ≤ 2 * (grid n).card * q n ∧ B Y)
    (fun _ h => h) (fun Y h => ⟨Nat.le_floor h.1, le_of_lt h.2⟩)
    (show k n + (j n-k n) ≤ j n by omega) hcost hgap ha
  have hs : exp (-((grid n).card * q n) / 4) ≤ exp (-((K+1)*(m n*d n))) := by
    rw [exp_le_exp]
    have h₁ := (le_div_iff₀ (show 0 < m n*d n by linarith)).mp hfastn
    linarith
  exact lt_of_le_of_lt (remove_size_limit (grid n) hqn B)
    ((add_lt_add_of_lt_of_le hB hs).trans_le (double_exp_bound hv'))

end
end RandomGrid.Coupling
