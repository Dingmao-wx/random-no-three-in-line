import RandomGrid.Arithmetic

/-! The height window n^δ < h ≤ n^(1−2δ) used in (10). -/
namespace RandomGrid.Directions
open Finset Real
noncomputable section

def height (n : ℕ) (a : ℝ) := ⌊exp (a*logN n)⌋₊
def window (n : ℕ) (δ : ℝ) :=
  primitive (height n (1-2*δ)) \ primitive (height n δ)

variable {n h j : ℕ} {F : ℝ → ℝ} {δ a B K : ℝ}

theorem logN_nn (hn : 0 < n) : 0 ≤ logN n := log_nonneg (by exact_mod_cast hn)

theorem height_pos (hn : 0 < n) (ha : 0 ≤ a) : 0 < height n a := by
  apply Nat.le_floor
  rw [Nat.cast_one]
  exact one_le_exp (mul_nonneg ha (logN_nn hn))

theorem height_error (hn : 0 < n) (ha : 0 ≤ a) :
    |logN (height n a) - a*logN n| ≤ 1 := by
  have hp : (1:ℝ) ≤ height n a := by exact_mod_cast height_pos hn ha
  have hh := zero_lt_one.trans_le hp
  have hu : (height n a:ℝ) ≤ exp (a*logN n) := Nat.floor_le (exp_pos _).le
  have hl : exp (a*logN n) ≤ 2*(height n a:ℝ) := by
    refine (Nat.lt_floor_add_one _).le.trans ?_
    unfold height at hp ⊢
    linarith
  have h₁ := log_le_log hh hu
  have h₂ := log_le_log (exp_pos _) hl
  rw [log_exp] at h₁
  rw [log_exp,log_mul (by norm_num) hh.ne'] at h₂
  rw [abs_le]
  change -1 ≤ log (height n a:ℝ) - a*logN n ∧ log (height n a:ℝ) - a*logN n ≤ 1
  constructor <;> linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem mem_window :
    (h,j) ∈ window n δ ↔ 0 < j ∧ j < h ∧ h.Coprime j ∧
      exp (δ*logN n) < h ∧ (h:ℝ) ≤ exp ((1-2*δ)*logN n) := by
  simp only [window,mem_sdiff,mem_primitive,height,Nat.le_floor_iff (exp_pos _).le]
  constructor
  · rintro ⟨⟨⟨hj,hh,hu⟩,hc⟩,ho⟩
    exact ⟨hj,hh,hc,lt_of_not_ge (fun h => ho ⟨⟨hj,hh,h⟩,hc⟩),hu⟩
  · rintro ⟨hj,hh,hc,hl,hu⟩
    exact ⟨⟨⟨hj,hh,hu⟩,hc⟩,fun ho => not_le.mpr hl ho.1.2.2⟩

theorem Regular.at_height (hf : Regular F B K) (hn : 0 < n) (ha : 0 ≤ a) :
    |prim F (height n a) - a*logN n*(6/π^2*integral F)| ≤
      directionBound B K + 6/π^2*B := by
  have he := hf.arithmetic (height_pos hn ha)
  have hr := abs_sub_le (prim F (height n a)) (logN (height n a)*(6/π^2*integral F))
    (a*logN n*(6/π^2*integral F))
  refine hr.trans (add_le_add he ?_)
  rw [← sub_mul,abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (height_error hn ha)).trans ?_
  rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 6/π^2)]
  exact mul_le_mul_of_nonneg_left hf.integral_bound (by positivity)

theorem Regular.window_sum (hf : Regular F B K) (hn : 0 < n)
    (hd : 0 < δ) (hu : δ < 1/4) :
    |(∑ z ∈ window n δ, term F z) - (1-3*δ)*logN n*(6/π^2*integral F)| ≤
      2*(directionBound B K + 6/π^2*B) := by
  have hs : primitive (height n δ) ⊆ primitive (height n (1-2*δ)) := by
    rintro ⟨h,j⟩ hz
    obtain ⟨⟨hj,hh,hH⟩,hc⟩ := mem_primitive.mp hz
    refine mem_primitive.mpr ⟨⟨hj,hh,hH.trans ?_⟩,hc⟩
    exact Nat.floor_mono (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (logN_nn hn)))
  have he := hf.at_height hn hd.le
  have he' := hf.at_height hn (by linarith : 0 ≤ 1-2*δ)
  rw [window,sum_sdiff_eq_sub hs]
  unfold prim at he he'
  rw [abs_le] at he he' ⊢
  constructor <;> linarith

end
end RandomGrid.Directions
