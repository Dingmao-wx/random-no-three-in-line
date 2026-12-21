import RandomGrid.Centres

/-! The half-open range [-1,1) contains exactly n(h+j) translated
levels. Each lies in the corresponding regular quadrature cell. -/
namespace RandomGrid.Directions
open Real Finset
noncomputable section

def leftEnd (N k : ℕ) := -1 + 2*(k:ℝ)/N
def firstLevel (n h j : ℕ) (a b : ℤ) :=
  (((n:ℤ)-1)*(a+b) - (n:ℤ)*(h+j) + 1)/2
def node (n h j : ℕ) (a b : ℤ) (k : ℕ) :=
  levelZ n h j a b (firstLevel n h j a b + k)

variable {n h j k : ℕ}

theorem left_zero (N : ℕ) : leftEnd N 0 = -1 := by simp [leftEnd]
theorem left_end {N : ℕ} (hp : 0 < N) : leftEnd N N = 1 := by
  rw [leftEnd,mul_div_cancel_right₀ _ (by positivity)]
  norm_num

theorem left_step (N k : ℕ) :
    leftEnd N (k+1) - leftEnd N k = 2/(N:ℝ) := by
  unfold leftEnd
  push_cast
  ring

theorem left_mono {N : ℕ} (hp : 0 < N) : StrictMono (leftEnd N) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [← sub_pos,left_step]
  positivity

theorem first_bounds (n h j : ℕ) (a b : ℤ) :
    0 ≤ 2*firstLevel n h j a b - ((n:ℤ)-1)*(a+b) + (n:ℤ)*(h+j) ∧
    2*firstLevel n h j a b - ((n:ℤ)-1)*(a+b) + (n:ℤ)*(h+j) < 2 := by
  unfold firstLevel
  omega

theorem node_cell (hn : 0 < n) (hh : 0 < h) (j : ℕ) (a b : ℤ) (k : ℕ) :
    node n h j a b k ∈ Set.Ico (leftEnd (n*(h+j)) k) (leftEnd (n*(h+j)) (k+1)) := by
  have hp : (0:ℝ) < n*((h:ℝ)+j) := by positivity
  let t := firstLevel n h j a b
  let z := 2*(t:ℝ) - ((n:ℝ)-1)*(a+b) + n*((h:ℝ)+j)
  have hz : 0 ≤ z ∧ z < 2 := by
    unfold z t
    exact_mod_cast first_bounds n h j a b
  have he : node n h j a b k - leftEnd (n*(h+j)) k = z / (n*((h:ℝ)+j)) := by
    unfold node levelZ leftEnd z t
    push_cast
    field_simp
    ring
  constructor
  · apply sub_nonneg.mp
    rw [he]
    exact div_nonneg hz.1 hp.le
  · rw [← sub_lt_sub_iff_right (leftEnd (n*(h+j)) k),he,left_step,Nat.cast_mul,Nat.cast_add]
    exact (div_lt_div_iff_of_pos_right hp).mpr hz.2

theorem node_range (hn : 0 < n) (hh : 0 < h) (a b : ℤ) (hk : k < n*(h+j)) :
    node n h j a b k ∈ Set.Ico (-1:ℝ) 1 := by
  have hp := Nat.zero_lt_of_lt hk
  have ht := node_cell hn hh j a b k
  have h₁ := (left_mono hp).monotone (Nat.zero_le k)
  have h₂ := (left_mono hp).monotone (show k+1 ≤ n*(h+j) from hk)
  rw [left_zero] at h₁
  rw [left_end hp] at h₂
  exact ⟨h₁.trans ht.1,ht.2.trans_le h₂⟩

theorem level_mem (hn : 0 < n) (hh : 0 < h) {a b t : ℤ}
    (ht : levelZ n h j a b t ∈ Set.Ico (-1:ℝ) 1) :
    ∃ k ∈ range (n*(h+j)), firstLevel n h j a b + k = t := by
  have he : levelZ n h j a b t + 1 =
      (2*(t:ℝ)-((n:ℝ)-1)*(a+b)+n*((h:ℝ)+j))/(n*((h:ℝ)+j)) := by
    unfold levelZ
    field_simp
    ring
  have hp : (0:ℝ) < n*((h:ℝ)+j) := by positivity
  have ht₁ : 0 ≤ levelZ n h j a b t + 1 := by linarith [ht.1]
  have ht₂ : levelZ n h j a b t + 1 < 2 := by linarith [ht.2]
  rw [he,le_div_iff₀ hp,zero_mul] at ht₁
  rw [he,div_lt_iff₀ hp] at ht₂
  have ha : 0 ≤ 2*t-((n:ℤ)-1)*(a+b)+(n:ℤ)*(h+j) := by exact_mod_cast ht₁
  have hb : 2*t-((n:ℤ)-1)*(a+b)+(n:ℤ)*(h+j) < 2*((n:ℤ)*(h+j)) := by exact_mod_cast ht₂
  have hf := first_bounds n h j a b
  have h₁ : firstLevel n h j a b ≤ t := by omega
  have h₂ : t - firstLevel n h j a b < ((n*(h+j):ℕ):ℤ) := by
    push_cast
    omega
  exact ⟨(t-firstLevel n h j a b).toNat,mem_range.mpr (by omega),by omega⟩

end
end RandomGrid.Directions
