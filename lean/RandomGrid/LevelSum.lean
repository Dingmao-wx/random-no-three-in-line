import RandomGrid.LevelMesh
import RandomGrid.CubeMean

/-! Quadrature for the translated projection levels, including empty lines. -/
namespace RandomGrid.Directions
open Real Finset MeasureTheory
noncomputable section
variable {N : ℕ} {B K : ℝ} {T : Test}

theorem cell_interval (hp : 0 < N) {k : ℕ} (hk : k < N) :
    Set.uIcc (leftEnd N k) (leftEnd N (k+1)) ⊆ Set.Icc (-1:ℝ) 1 := by
  rw [Set.uIcc_of_le ((left_mono hp).monotone (Nat.le_succ k))]
  have h₁ := (left_mono hp).monotone (Nat.zero_le k)
  have h₂ := (left_mono hp).monotone (show k+1 ≤ N from hk)
  rw [left_zero] at h₁
  rw [left_end hp] at h₂
  exact Set.Icc_subset_Icc h₁ h₂

theorem quadrature {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (-1:ℝ) 1))
    (hk : 0 ≤ K)
    (hl : ∀ x ∈ Set.Icc (-1:ℝ) 1, ∀ y ∈ Set.Icc (-1:ℝ) 1, |g x-g y| ≤ K*|x-y|)
    (hp : 0 < N) (u : ℕ → ℝ)
    (hu : ∀ i < N, u i ∈ Set.Ico (leftEnd N i) (leftEnd N (i+1))) :
    |(∑ i ∈ range N, g (u i)) - (N:ℝ)*((∫ z in (-1:ℝ)..1, g z)/2)| ≤ 2*K := by
  have hn : (0:ℝ) < N := by positivity
  have hi (i : ℕ) (h : i < N) : IntervalIntegrable g volume (leftEnd N i) (leftEnd N (i+1)) :=
    (hg.mono (cell_interval hp h)).intervalIntegrable
  have hcell (i : ℕ) (h : i < N) :
      |2/(N:ℝ)*g (u i) - ∫ z in leftEnd N i..leftEnd N (i+1), g z| ≤
        K*(2/N)*(2/N) := by
    have he : 2/(N:ℝ)*g (u i) = ∫ _z in leftEnd N i..leftEnd N (i+1), g (u i) := by
      rw [intervalIntegral.integral_const,smul_eq_mul,left_step]
    rw [he,← intervalIntegral.integral_sub intervalIntegrable_const (hi i h),← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K*(2/N)) ?_).trans ?_
    · intro x hx
      have hm := (left_mono hp).monotone (Nat.le_succ i)
      have hsub := cell_interval hp h
      rw [Set.uIcc_of_le hm] at hsub
      rw [Set.uIoc_of_le hm] at hx
      have hh := hu i h
      rw [Real.norm_eq_abs]
      refine (hl _ (hsub ⟨hh.1,hh.2.le⟩) _ (hsub ⟨hx.1.le,hx.2⟩)).trans ?_
      apply mul_le_mul_of_nonneg_left _ hk
      rw [← left_step N i,abs_le]
      constructor <;> linarith [hh.1,hh.2,hx.1,hx.2]
    · rw [left_step,abs_of_pos (by positivity : 0 < 2/(N:ℝ))]
  have hh := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := range N)
    (fun i hi' => hcell i (mem_range.mp hi')))
  rw [sum_sub_distrib,← mul_sum,intervalIntegral.sum_integral_adjacent_intervals hi,
    left_zero,left_end hp,sum_const,card_range,nsmul_eq_mul] at hh
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2/(N:ℝ))
  rw [← abs_of_pos (by positivity : 0 < 2/(N:ℝ)),← abs_mul,abs_of_pos (by positivity : 0 < 2/(N:ℝ))]
  convert hh using 1
  · congr 1
    field_simp
    ring
  · field_simp
    ring

theorem Admissible.level_sum {n h j : ℕ} (ht : Admissible T B K) (hn : 0 < n)
    (hh : 0 < h) (l : Label) (a b : ℤ) {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) (1/2)) :
    |(∑ i ∈ Finset.range (n*(h+j)), T l y (node n h j a b i)^3) -
      ((n*(h+j):ℕ):ℝ)*cubeMean T l y| ≤ 2*(3*B^2*K) := by
  have hl : LipschitzOnWith ⟨K,ht.lip⟩ (T l y) (Set.Icc (-1:ℝ) 1) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx z hz
    simpa only [Real.dist_eq,sub_self,abs_zero,zero_add] using ht.diff l y hy x hx y hy z hz
  have hk := ht.lip
  apply quadrature (hl.continuousOn.pow 3) (by positivity) _ (by positivity) _
    (fun i _ => node_cell hn hh j a b i)
  intro x hx z hz
  have he := ht.diff l y hy x hx y hy z hz
  rw [sub_self,abs_zero,zero_add] at he
  rw [mul_assoc (3*B^2)]
  exact (cube_diff (ht.range l y hy x hx) (ht.range l y hy z hz)).trans
    (mul_le_mul_of_nonneg_left he (by positivity))

end
end RandomGrid.Directions
