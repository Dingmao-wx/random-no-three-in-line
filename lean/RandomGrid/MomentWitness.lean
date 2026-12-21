import RandomGrid.Transfer

/-! Exponential-scale second moment method for all real orders 1+θ > 1.
A truncation argument avoids taking logarithms at zero. -/
namespace RandomGrid
open Finset Real Filter Topology
noncomputable section

/-- Upper exponential rate at most r, with speed v. -/
def UpperRate (v F : ℕ → ℝ) (r : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, F n ≤ exp ((r+ε)*v n)

/-- Lower exponential rate at least r, with speed v. -/
def LowerRate (v F : ℕ → ℝ) (r : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, exp ((r-ε)*v n) ≤ F n

def ExactRate (v F : ℕ → ℝ) (r : ℝ) := LowerRate v F r ∧ UpperRate v F r

theorem truncate_point {z θ : ℝ} (hz : 0 ≤ z) (ht : 0 < θ) (a H : ℝ) :
    z ≤ exp a + (if exp a ≤ z then exp H else 0) + exp (-(H*θ)) * z^(1+θ) := by
  have hpos := mul_nonneg (exp_pos (-(H*θ))).le (Real.rpow_nonneg hz (1+θ))
  split
  next h =>
    by_cases he : z ≤ exp H
    · linarith [exp_pos a]
    · have hl := (exp_pos H).trans (lt_of_not_ge he)
      have h₁ := Real.rpow_le_rpow (exp_pos H).le (le_of_not_ge he) ht.le
      have h₂ : z ≤ exp (-(H*θ)) * z^(1+θ) := by
        rw [exp_neg, inv_mul_eq_div, le_div_iff₀ (exp_pos _), exp_mul,
          Real.rpow_add hl, Real.rpow_one]
        exact mul_le_mul_of_nonneg_left h₁ hz
      linarith [exp_pos a, exp_pos H]
  next h => linarith

theorem truncate_sum {ι : Type*} (s : Finset ι) (w z : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hz : ∀ i ∈ s, 0 ≤ z i) (hn : ∑ i ∈ s, w i = 1)
    {θ : ℝ} (ht : 0 < θ) (a H : ℝ) :
    (∑ i ∈ s, w i * z i) ≤ exp a +
      (∑ i ∈ s.filter (fun i => exp a ≤ z i), w i) * exp H +
      exp (-(H*θ)) * (∑ i ∈ s, w i * z i^(1+θ)) := by
  calc
    _ ≤ ∑ i ∈ s, (w i * exp a + (if exp a ≤ z i then w i else 0) * exp H +
          exp (-(H*θ)) * (w i * z i^(1+θ))) := by
      apply sum_le_sum
      intro i hi
      have h := mul_le_mul_of_nonneg_left (truncate_point (hz i hi) ht a H) (hw i hi)
      split <;> rename_i he <;> simp only [he, if_true, if_false] at h <;> linarith
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib, ← sum_mul, hn, one_mul, ← sum_mul, ← mul_sum,
        sum_filter]

theorem truncated_probability {M F P r a H δ θ v ε : ℝ}
    (hv : 0 < v) (he : 2 < ε*v)
    (ha : 2*ε ≤ r-a) (hh : H = r + δ/2)
    (hd : 4*ε ≤ δ) (hg : 8*ε ≤ θ*δ)
    (hM : exp ((r-ε)*v) ≤ M)
    (hF : F ≤ exp (((1+θ)*r+ε)*v))
    (h : M ≤ exp (a*v) + P * exp (H*v) + exp (-(H*v*θ)) * F) :
    exp (-(δ*v)) ≤ P := by
  by_contra! hP
  have ha' : exp (a*v) ≤ exp ((r-2*ε)*v) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hv.le)
  have hb' : P * exp (H*v) ≤ exp ((r-2*ε)*v) := by
    refine (mul_le_mul_of_nonneg_right hP.le (exp_pos _).le).trans ?_
    rw [← exp_add, exp_le_exp, hh]
    linarith [mul_le_mul_of_nonneg_right hd hv.le]
  have hc' : exp (-(H*v*θ)) * F ≤ exp ((r-2*ε)*v) := by
    refine (mul_le_mul_of_nonneg_left hF (exp_pos _).le).trans ?_
    rw [← exp_add, exp_le_exp, hh]
    linarith [mul_le_mul_of_nonneg_right hg hv.le]
  have hx : 3 * exp ((r-2*ε)*v) < exp ((r-ε)*v) := by
    have h₁ : 3 < exp (ε*v) := by linarith [Real.add_one_le_exp (ε*v)]
    rw [show (r-ε)*v = ε*v+(r-2*ε)*v by ring, exp_add]
    exact mul_lt_mul_of_pos_right h₁ (exp_pos _)
  linarith

namespace Coupling

def layerMoment (p : ℕ → ℝ) (j : ℕ → ℕ) (q : ℝ) (n : ℕ) :=
  ∑ R ∈ (grid n).powerset, bern (grid n) (p n) R * (Z R (j n) : ℝ)^q

variable {v p : ℕ → ℝ} {j : ℕ → ℕ} {r a θ : ℝ}

/-- The subexponential-probability input in transfer_counts. -/
theorem moment_witness (hv : Tendsto v atTop atTop)
    (hp : ∀ᶠ n in atTop, p n ∈ Set.Icc (0:ℝ) 1)
    (ht : 0 < θ) (ha : a < r)
    (hM : LowerRate v (layerMoment p j 1) r)
    (hF : UpperRate v (layerMoment p j (1+θ)) ((1+θ)*r))
    (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ n in atTop, exp (-(δ*v n)) ≤
      prob (grid n) (p n) (fun R => exp (a*v n) ≤ (Z R (j n) : ℝ)) := by
  let ε := min ((r-a)/2) (min (δ/4) (θ*δ/8))
  have he : 0 < ε := by
    have hr := sub_pos.mpr ha
    unfold ε
    positivity
  have he₁ : 2*ε ≤ r-a := by linarith [show ε ≤ (r-a)/2 from min_le_left _ _]
  have he₂ : 4*ε ≤ δ := by
    have : ε ≤ δ/4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have he₃ : 8*ε ≤ θ*δ := by
    have : ε ≤ θ*δ/8 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  filter_upwards [hv.eventually_gt_atTop 0, hp, (hv.const_mul_atTop he).eventually_gt_atTop 2,
    hM ε he, hF ε he] with n hn hpn hev hmn hfn
  rw [prob_bern]
  apply truncated_probability hn hev he₁ rfl he₂ he₃ hmn hfn
  simpa only [layerMoment, Real.rpow_one] using
    truncate_sum (grid n).powerset (bern (grid n) (p n)) (fun R => (Z R (j n) : ℝ))
      (fun _ _ => bern_nonneg hpn.1 hpn.2 _ _) (fun _ _ => Nat.cast_nonneg _)
      (bern_sum _ _) ht (a*v n) ((r+δ/2)*v n)

end Coupling
end
end RandomGrid
