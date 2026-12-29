import SlicePeak

/-! Quantitative contraction at one output of a stochastic kernel.
    All sums are over the full index types, with no finite cutoff. -/
namespace SliceLaw
noncomputable section

theorem kernel_loss {ι τ : Type*} (a : ι → ℝ) (K : ι → τ → ℝ)
    (ha : Summable a) (hk : ∀ i j, 0 ≤ K i j) (hs : ∀ i, HasSum (K i) 1)
    (l r : ι) (j : τ) (hl : 0 ≤ a l) (hr : a r ≤ 0) :
    2 * min (|a l| * K l j) (|a r| * K r j) ≤
      (∑' i, |a i|) - ∑' y, |∑' i, a i * K i y| := by
  let F := fun i y => |a i| * K i y
  let G := fun i y => a i * K i y
  have hF : Summable (Function.uncurry F) := by
    rw [summable_prod_of_nonneg (f := Function.uncurry F) (fun p => mul_nonneg (abs_nonneg _) (hk p.1 p.2))]
    constructor
    · intro i
      change Summable (fun y => |a i| * K i y)
      exact (hs i).summable.mul_left |a i|
    · change Summable (fun i => ∑' y, |a i| * K i y)
      simpa only [tsum_mul_left, (hs _).tsum_eq, mul_one] using ha.abs
  have hcol (y : τ) : Summable (fun i => F i y) := hF.prod_symm.prod_factor y
  have heq (i : ι) (y : τ) : ‖G i y‖ = F i y := by
    simp [G, F, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hk i y)]
  have hn (y : τ) : Summable (fun i => ‖G i y‖) := by
    simp_rw [heq]
    exact hcol y
  have ht (y : τ) : |∑' i, G i y| ≤ ∑' i, F i y := by
    simpa only [heq, Real.norm_eq_abs] using norm_tsum_le_tsum_norm (hn y)
  have hu : Summable (fun y => ∑' i, F i y) := hF.prod_symm.prod
  have hv := Summable.of_nonneg_of_le (fun y => abs_nonneg _) ht hu
  have hm : (∑' y, ∑' i, F i y) = ∑' i, |a i| := by
    rw [hF.tsum_comm]
    simp only [F, tsum_mul_left, (hs _).tsum_eq, mul_one]
  rw [← hm, ← hu.tsum_sub hv]
  refine le_trans ?_ ((hu.sub hv).le_tsum j (fun y _ => sub_nonneg.mpr (ht y)))
  change _ ≤ (∑' i, F i j) - |∑' i, G i j|
  have hg := (hn j).of_norm
  rcases le_total 0 (∑' i, G i j) with h|h
  · rw [abs_of_nonneg h, ← (hcol j).tsum_sub hg]
    refine le_trans ?_ (((hcol j).sub hg).le_tsum r (fun i _ => ?_))
    · change _ ≤ F r j - G r j
      have hmin := min_le_right (|a l| * K l j) (|a r| * K r j)
      simp only [F, G, abs_of_nonpos hr] at *
      linarith
    · change 0 ≤ F i j - G i j
      rw [← heq, Real.norm_eq_abs]
      exact sub_nonneg.mpr (le_abs_self _)
  · rw [abs_of_nonpos h, sub_neg_eq_add, ← (hcol j).tsum_add hg]
    refine le_trans ?_ (((hcol j).add hg).le_tsum l (fun i _ => ?_))
    · change _ ≤ F l j + G l j
      have hmin := min_le_left (|a l| * K l j) (|a r| * K r j)
      simp only [F, G, abs_of_nonneg hl] at *
      linarith
    · change 0 ≤ F i j + G i j
      rw [← heq, Real.norm_eq_abs]
      linarith [neg_le_abs (G i j)]

def retain (p : ℝ) (i j : ℕ) : ℝ := p^j * (1-p)^(i-j) * i.choose j

theorem retain_sum (p : ℝ) (i : ℕ) : HasSum (retain p i) 1 := by
  have hz (j : ℕ) (hj : j ∉ Finset.range (i+1)) : retain p i j = 0 := by
    simp only [Finset.mem_range] at hj
    simp [retain, Nat.choose_eq_zero_of_lt (show i < j by omega)]
  have he : (∑ j ∈ Finset.range (i+1), retain p i j) = 1 := by
    simp only [retain, ← add_pow, add_sub_cancel, add_sub_cancel_left, one_pow]
  rw [← he]
  exact hasSum_sum_of_ne_finset_zero hz

theorem thinning_loss (a : ℕ → ℝ) (ha : Summable a) (j : ℕ) {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hop : (0 ≤ a j ∧ a (j+1) ≤ 0) ∨ (a j ≤ 0 ∧ 0 ≤ a (j+1))) :
    2 * p^j * min |a j| (((j:ℝ)+1)*(1-p)*|a (j+1)|) ≤
    (∑' i, |a i|) - ∑' y, |∑' i, a i * retain p i y| := by
  have hn (i k : ℕ) : 0 ≤ retain p i k := by
    unfold retain
    have := sub_nonneg.mpr hp'
    positivity
  have he : 2 * p^j * min |a j| (((j:ℝ)+1)*(1-p)*|a (j+1)|) =
      2 * min (|a j| * retain p j j) (|a (j+1)| * retain p (j+1) j) := by
    rw [mul_assoc, mul_min_of_nonneg _ _ (pow_nonneg hp j)]
    congr 2 <;> simp [retain, Nat.choose_succ_self_right] <;> ring
  rw [he]
  rcases hop with ⟨hl,hr⟩ | ⟨hr,hl⟩
  · exact kernel_loss a _ ha hn (retain_sum p) j (j+1) j hl hr
  · rw [min_comm]
    exact kernel_loss a _ ha hn (retain_sum p) (j+1) j j hl hr

end
end SliceLaw
