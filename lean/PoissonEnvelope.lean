import CriticalLists

/-! Quadratic envelopes for Poisson expectations. The function used for
the envelope may be unbounded. Only the two test functions are bounded. -/
namespace Conditioning.Bridges
open Filter Topology Finset Real Decouple Stein Slices
noncomputable section
open scoped Classical

variable {μ K a b z : ℝ} {φ g h : ℕ → ℝ}

def LipLine (K : ℝ) (φ : ℕ → ℝ) :=
  ∀ i j : ℕ, |φ i - φ j| ≤ K * |(i:ℝ)-j|

theorem line_center (hK : 0 ≤ K) (hl : LipLine K φ) (μ : ℝ) :
    ∃ x : ℝ, ∀ i : ℕ, |φ i - x| ≤ K * |(i:ℝ)-μ| := by
  let u := fun i : ℕ => φ i + K * |(i:ℝ)-μ|
  have ht (i j : ℕ) : φ i - K * |(i:ℝ)-μ| ≤ u j := by
    have he := (le_abs_self _).trans ((hl i j).trans
      (mul_le_mul_of_nonneg_left (abs_sub_le (i:ℝ) μ (j:ℝ)) hK))
    rw [abs_sub_comm μ] at he
    unfold u
    linarith
  have hb : BddBelow (Set.range u) :=
    ⟨φ 0-K*|(0:ℝ)-μ|,by rintro _ ⟨j,rfl⟩; simpa using ht 0 j⟩
  refine ⟨sInf (Set.range u),fun i => abs_le.mpr ⟨?_,?_⟩⟩
  · have h := csInf_le hb (Set.mem_range_self i)
    unfold u at h
    linarith
  · have h : φ i-K*|(i:ℝ)-μ| ≤ sInf (Set.range u) :=
      le_csInf (Set.range_nonempty u) (by rintro _ ⟨j,rfl⟩; exact ht i j)
    linarith

theorem line_sum (hm : 0 ≤ μ) (hl : LipLine K φ) :
    HasSum (fun i => poissonMass μ i * φ i) (Stein.mean μ φ) := by
  have hs := ((poisson_first μ).mul_left K).add ((poisson_total μ).mul_left |φ 0|)
  apply Summable.hasSum
  refine Summable.of_norm_bounded _ hs.summable ?_
  intro i
  have h1 : |φ i| ≤ K*(i:ℝ) + |φ 0| := by
    have hh := hl i 0
    rw [Nat.cast_zero,sub_zero,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) i)] at hh
    simpa only [sub_zero] using (abs_sub_le (φ i) (φ 0) 0).trans
      (add_le_add hh (le_refl _))
  have hp : 0 ≤ poissonMass μ i := by unfold poissonMass; positivity
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hp]
  exact (mul_le_mul_of_nonneg_left h1 hp).trans_eq (by ring)

theorem line_contract (hm : 0 ≤ μ) (hg : LipLine K g) (hh : LipLine K h)
    (hd : ∀ i, |g i-h i| ≤ a) : |Stein.mean μ g - Stein.mean μ h| ≤ a := by
  have ht := (line_sum hm hg).sub (line_sum hm hh)
  have hc := (poisson_total μ).mul_right a
  rw [one_mul] at hc
  have hb (i : ℕ) : |poissonMass μ i*g i-poissonMass μ i*h i| ≤ poissonMass μ i*a := by
    have hp : 0 ≤ poissonMass μ i := by unfold poissonMass; positivity
    rw [← mul_sub,abs_mul,abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left (hd i) hp
  exact abs_le.mpr ⟨hasSum_le (fun i => (abs_le.mp (hb i)).1) hc.neg ht,
    hasSum_le (fun i => (abs_le.mp (hb i)).2) ht hc⟩

theorem poisson_centered_square (μ : ℝ) :
    HasSum (fun i : ℕ => poissonMass μ i * ((i:ℝ)-μ)^2) μ := by
  have h : HasSum (fun i : ℕ => (i:ℝ)^2*poissonMass μ i) (μ*(μ+1)) := by
    rw [← hasSum_nat_add_iff' 1,sum_range_one,Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),
      zero_mul,sub_zero]
    apply (((poisson_first μ).add (poisson_total μ)).mul_left μ).congr_fun
    intro i
    rw [sq,mul_assoc,pm_step]
    push_cast
    ring
  have hs := (h.sub ((poisson_first μ).mul_left (2*μ))).add ((poisson_total μ).mul_left (μ^2))
  rw [show μ*(μ+1)-2*μ*μ+μ^2*1 = μ by ring] at hs
  exact hs.congr_fun (fun i => by ring)

theorem unit_series (hm : 0 ≤ μ) (hg : ∀ i, |g i| ≤ 1) :
    HasSum (fun i => poissonMass μ i*g i) (Stein.mean μ g) := by
  apply Summable.hasSum
  refine Summable.of_norm_bounded _ (poisson_total μ).summable ?_
  intro i
  have hp : 0 ≤ poissonMass μ i := by unfold poissonMass; positivity
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hp]
  exact mul_le_of_le_one_right hp (hg i)

set_option maxHeartbeats 600000 in
theorem line_envelope (hm : 0 ≤ μ) (hK : 0 ≤ K) (hl : LipLine K φ) (ha : 0 ≤ a)
    (hg : ∀ i, |g i| ≤ 1) (hh : ∀ i, |h i| ≤ 1)
    (hd : ∀ i, |g i-h i| ≤ b + a*(φ i-z)^2) :
    |Stein.mean μ g - Stein.mean μ h| ≤ b + a*(K^2*μ + (Stein.mean μ φ-z)^2) := by
  obtain ⟨x,hx⟩ := line_center hK hl μ
  let B := b + a*(z^2-x^2)
  let L := a*2*(x-z)
  have hu := (((poisson_total μ).mul_left B).add ((line_sum hm hl).mul_left L)).add
    ((poisson_centered_square μ).mul_left (a*K^2))
  have ht := (unit_series hm hg).sub (unit_series hm hh)
  have hb (i : ℕ) :
      |poissonMass μ i*g i-poissonMass μ i*h i| ≤ B*poissonMass μ i +
        L*(poissonMass μ i*φ i) + a*K^2*(poissonMass μ i*((i:ℝ)-μ)^2) := by
    have hp : 0 ≤ poissonMass μ i := by unfold poissonMass; positivity
    have hv := pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
    rw [sq_abs,mul_pow,sq_abs] at hv
    rw [← mul_sub,abs_mul,abs_of_nonneg hp]
    have he : |g i-h i| ≤ B + L*φ i + a*K^2*((i:ℝ)-μ)^2 := by
      unfold B L
      linarith only [hd i,mul_le_mul_of_nonneg_left hv ha]
    exact (mul_le_mul_of_nonneg_left he hp).trans_eq (by ring)
  refine (abs_le.mpr ⟨hasSum_le (fun i => (abs_le.mp (hb i)).1) hu.neg ht,
    hasSum_le (fun i => (abs_le.mp (hb i)).2) ht hu⟩).trans ?_
  unfold B L
  linarith only [mul_nonneg ha (sq_nonneg (Stein.mean μ φ-x))]

end
end Conditioning.Bridges
