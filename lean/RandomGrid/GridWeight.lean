import RandomGrid.ProfileOne

/-! Normalization of the smooth grid weights, including a quantitative
bound on the deviation of the raw weight sum from one. -/
namespace RandomGrid.Directions
open Real MeasureTheory Finset Filter
noncomputable section

variable {n : ℕ} {μ : Measure Box} [IsProbabilityMeasure μ] {f : Plane → ℝ}

def gridMass (f : Plane → ℝ) (n : ℕ) := ∑ x : Point n, rawWeight f x

def weight (f : Plane → ℝ) (x : Point n) := rawWeight f x / gridMass f n

theorem Interior.grid_error (hf : Interior μ f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → |gridMass f n - 1| ≤ C/n := by
  obtain ⟨A,ha,h⟩ := hf.raw_estimate
  obtain ⟨_,K,ht⟩ := hf.profile_regular
  have hk := ht.lip
  refine ⟨3*A+2*K/3,by positivity,?_⟩
  intro n hn
  have hp : 0 < n := by omega
  let d := shortNormal hn
  have hu := hf.ideal_sum ht hp d
  have he : |gridMass f n - ∑ k ∈ range (count d), idealMass f d k| ≤
      (count d:ℝ) * (A/(n:ℝ)^2) := by
    rw [gridMass,← mass_sum (rawWeight f) d,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hs := sum_le_sum (s := range (count d)) (fun k hk' => h d hn k (mem_range.mp hk'))
    rwa [sum_const,card_range,nsmul_eq_mul] at hs
  refine (abs_sub_le _ _ _).trans ((add_le_add he hu).trans ?_)
  rw [show count d = n*3 from short_count hn,Nat.cast_mul,Nat.cast_ofNat]
  apply le_of_eq
  field_simp
  ring

theorem Interior.grid_positive (hf : Interior μ f) :
    ∀ᶠ n in atTop, 1/2 ≤ gridMass f n := by
  obtain ⟨C,_,he⟩ := hf.grid_error
  obtain ⟨M,hM⟩ := exists_nat_gt (2*C)
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop M] with n hn hm
  have h : C/(n:ℝ) ≤ 1/2 := by
    have hl : 2*C ≤ n := hM.le.trans (Nat.cast_le.mpr hm)
    rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < n) : (0:ℝ) < n)]
    linarith
  linarith [(abs_le.mp ((he n hn).trans h)).1]

omit [IsProbabilityMeasure μ] in
theorem Interior.weight_nonneg (hf : Interior μ f) (x : Point n) : 0 ≤ weight f x := by
  have h : ∀ x : Point n, 0 ≤ rawWeight f x :=
    fun x => div_nonneg (mul_nonneg (by norm_num) (hf.nonneg _)) (sq_nonneg _)
  exact div_nonneg (h x) (sum_nonneg (fun x _ => h x))

theorem Interior.weight_sum (hf : Interior μ f) :
    ∀ᶠ n in atTop, ∑ x : Point n, weight f x = 1 := by
  filter_upwards [hf.grid_positive] with n hn
  simp only [weight,← sum_div]
  exact div_self (show gridMass f n ≠ 0 by linarith)

theorem Interior.weight_cap (hf : Interior μ f) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ x : Point n, weight f x ≤ C/(n:ℝ)^2 := by
  obtain ⟨B,hB⟩ := hf.compact.exists_bound_of_continuous hf.smooth.continuous
  have hb := (norm_nonneg _).trans (hB 0)
  refine ⟨8*B+1,by positivity,?_⟩
  filter_upwards [hf.grid_positive] with n hn
  intro x
  rw [weight,rawWeight,div_right_comm]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [div_le_iff₀ (by linarith : 0 < gridMass f n)]
  have h := hB (embed x)
  rw [norm_eq_abs,abs_of_nonneg (hf.nonneg _)] at h
  nlinarith

end
end RandomGrid.Directions
