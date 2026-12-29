import ModalRank

/-! A finite form of the local cut comparison for integer-valued ranks.
    Weights are joint source and target masses of directed moves.
    Symmetry and conservation at each vertex are not assumed. -/
namespace ModalRank
open Finset
noncomputable section

def band (k l r : ℤ) (a : ℝ) : ℝ := if k < r ∧ r ≤ l then a else 0

theorem band_cuts {k l : ℤ} (h : k ≤ l) (r : ℤ) (a : ℝ) :
    band k l r a = cut k r a - cut l r a := by
  unfold band cut
  split_ifs <;> first | omega | ring

theorem band_change {k l r s : ℤ} (a b : ℝ) (hm : |s-r| ≤ 1) :
    |band k l s b - band k l s a| ≤ band (k-1) (l+1) r |b-a| := by
  rw [abs_le] at hm
  unfold band
  split_ifs <;> first | omega | simp [abs_nonneg]

theorem edge_strip {k l r s : ℤ} (h : k ≤ l) (a b : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hm : |s-r| ≤ 1) :
    |band k l s b - band k l r a - (hit k r a - hit l r a)| ≤
      band (k-1) (l+1) r |b-a| + failed k r s + failed l r s := by
  have h1 := crossing k r s a a ha ha' hm
  have h2 := crossing l r s a a ha ha' hm
  simp only [sub_self, abs_zero, zero_add] at h1 h2
  have h3 := band_change (k := k) (l := l) a b hm
  rw [band_cuts h, band_cuts h] at h3 ⊢
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith

variable {ι : Type*}

theorem strip_sum (E : Finset ι) (r s : ι → ℤ) (a b w : ι → ℝ) {k l : ℤ}
    (h : k ≤ l) (ha : ∀ i ∈ E, 0 ≤ a i ∧ a i ≤ 1)
    (hw : ∀ i ∈ E, 0 ≤ w i) (hm : ∀ i ∈ E, w i ≠ 0 → |s i-r i| ≤ 1) :
    |(∑ i ∈ E, w i * (band k l (s i) (b i) - band k l (r i) (a i))) -
      ∑ i ∈ E, w i * (hit k (r i) (a i) - hit l (r i) (a i))| ≤
    ∑ i ∈ E, w i * (band (k-1) (l+1) (r i) |b i-a i| +
        failed k (r i) (s i) + failed l (r i) (s i)) := by
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i hi
  by_cases h0 : w i = 0
  · simp [h0]
  rw [← mul_sub, abs_mul, abs_of_nonneg (hw i hi)]
  exact mul_le_mul_of_nonneg_left
    (edge_strip h _ _ (ha i hi).1 (ha i hi).2 (hm i hi h0)) (hw i hi)

theorem balance_band (S : Finset ι) (w : ι → ι → ℝ) (v : ι → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S, w i j * (v j - v i)) =
      ∑ i ∈ S, ((∑ j ∈ S, w j i) - ∑ j ∈ S, w i j) * v i := by
  simp only [mul_sub, sub_mul, sum_sub_distrib, sum_mul]
  rw [sum_comm (s := S) (t := S) (f := fun i j => w i j * v j)]


theorem hit_bound (k r : ℤ) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    |hit k r a| ≤ hit k r 1 := by
  unfold hit
  split <;> simp [abs_of_nonneg ha, ha']

theorem strip_flatness (S : Finset ι) (w : ι → ι → ℝ) (r : ι → ℤ)
    (a m : ι → ℝ) (L : ℝ) {k l : ℤ} (h : k ≤ l)
    (ha : ∀ i ∈ S, 0 ≤ a i ∧ a i ≤ 1)
    (hw : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ w i j)
    (hm : ∀ i ∈ S, ∀ j ∈ S, w i j ≠ 0 → |r j-r i| ≤ 1) :
    |L*((∑ i ∈ S, m i * hit k (r i) (a i)) -
         ∑ i ∈ S, m i * hit l (r i) (a i))| ≤
     (∑ i ∈ S, |(∑ j ∈ S, w j i) - ∑ j ∈ S, w i j| * band k l (r i) 1) +
     (∑ i ∈ S, |(∑ j ∈ S, w i j) - L*m i| * (hit k (r i) 1 + hit l (r i) 1)) +
     ∑ i ∈ S, ∑ j ∈ S, w i j * (band (k-1) (l+1) (r i) |a j-a i| +
        failed k (r i) (r j) + failed l (r i) (r j)) := by
  let v := fun i => band k l (r i) (a i)
  let u := fun i => hit k (r i) (a i) - hit l (r i) (a i)
  let D := fun i => ∑ j ∈ S, w i j
  let J := fun i => ∑ j ∈ S, w j i
  have hf : |∑ i ∈ S, (J i - D i) * v i| ≤
      ∑ i ∈ S, |J i - D i| * band k l (r i) 1 := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i hi
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    unfold v band
    split <;> simp [abs_of_nonneg (ha i hi).1, (ha i hi).2]
  have hd : |(∑ i ∈ S, D i * u i) - L * (∑ i ∈ S, m i * u i)| ≤
      ∑ i ∈ S, |D i - L*m i| * (hit k (r i) 1 + hit l (r i) 1) := by
    rw [mul_sum, ← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i hi
    rw [← mul_assoc, ← sub_mul, abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact (abs_sub _ _).trans (add_le_add
      (hit_bound k _ (ha i hi).1 (ha i hi).2) (hit_bound l _ (ha i hi).1 (ha i hi).2))
  have he : |(∑ i ∈ S, (J i - D i) * v i) - ∑ i ∈ S, D i * u i| ≤
      ∑ i ∈ S, ∑ j ∈ S, w i j * (band (k-1) (l+1) (r i) |a j-a i| +
        failed k (r i) (r j) + failed l (r i) (r j)) := by
    have hh := strip_sum (S ×ˢ S) (fun ij => r ij.1) (fun ij => r ij.2)
      (fun ij => a ij.1) (fun ij => a ij.2) (fun ij => w ij.1 ij.2) h
      (fun ij hij => ha _ (mem_product.mp hij).1)
      (fun ij hij => hw _ (mem_product.mp hij).1 _ (mem_product.mp hij).2)
      (fun ij hij => hm _ (mem_product.mp hij).1 _ (mem_product.mp hij).2)
    simp only [sum_product] at hh
    unfold J D
    rw [← balance_band S w v]
    simp only [sum_mul]
    exact hh
  have hx : (∑ i ∈ S, m i * u i) = (∑ i ∈ S, m i * hit k (r i) (a i)) -
      ∑ i ∈ S, m i * hit l (r i) (a i) := by
    simp only [u, mul_sub, sum_sub_distrib]
  rw [← hx]
  rw [abs_le] at hf hd he ⊢
  simp only [D,J] at hf hd he
  constructor <;> linarith only [hf,hd,he]


/-- A coupling that displaces the rank by at most K can only change the
    interval indicator near one of the endpoints. -/
theorem band_boundary {k l r s K : ℤ} (hK : |s-r| ≤ K)
    (hk : K < |r-k|) (hl : K < |r-l|) (a : ℝ) :
    band k l r a = band k l s a := by
  rw [abs_le] at hK
  rw [lt_abs] at hk hl
  unfold band
  split_ifs <;> first | rfl | omega

/-- Uniform joint approximation implies relative control at an atom of
    probability at least a times the largest atom. -/
theorem distance_at_atom {mass p peak a err d : ℝ}
    (ha : 0 < a) (hpeak : 0 < peak) (hp : a*peak ≤ p) (he : 0 ≤ err)
    (h : |mass - p*d| ≤ peak*err) :
    |mass/p-d| ≤ err/a := by
  have hp' := lt_of_lt_of_le (mul_pos ha hpeak) hp
  have hx : mass/p-d = (mass-p*d)/p := by
    rw [sub_div, mul_div_cancel_left₀ _ hp'.ne']
  rw [hx, abs_div, abs_of_pos hp', div_le_div_iff₀ hp' ha]
  calc
    _ ≤ peak*err*a := mul_le_mul_of_nonneg_right h ha.le
    _ = err*(a*peak) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp he

end
end ModalRank
