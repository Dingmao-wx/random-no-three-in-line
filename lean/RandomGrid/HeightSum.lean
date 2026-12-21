import RandomGrid.Shell

/-! Uniform sums over primitive heights, also with a short cutoff. -/
namespace RandomGrid.Scan
open Finset Real Directions
noncomputable section
open scoped Classical
variable {n : ℕ}

def shortDirs (n H : ℕ) := (univ : Finset (Dir n)).filter (fun d => ht d ≤ H)

theorem sum_by_height (n H : ℕ) (g : Dir n → ℝ) :
    ∑ d ∈ shortDirs n H, g d = ∑ h ∈ Icc 1 H, ∑ d ∈ shell n h, g d := by
  have he (h : ℕ) (hh : h ∈ Icc 1 H) :
      (shortDirs n H).filter (fun d => ht d = h) = shell n h := by
    ext d
    simp only [shortDirs,shell,mem_filter,mem_univ,true_and]
    constructor
    · exact And.right
    · exact fun h' => ⟨h'.trans_le (mem_Icc.mp hh).2,h'⟩
  have hm : ∀ d ∈ shortDirs n H, ht d ∈ Icc 1 H :=
    fun d hd => mem_Icc.mpr ⟨ht_pos d,(mem_filter.mp hd).2⟩
  rw [← sum_fiberwise_of_maps_to hm]
  exact sum_congr rfl fun h hh => by rw [he h hh]

theorem short_card (n H : ℕ) : (shortDirs n H).card ≤ 9*H^2 := by
  have hh := sum_by_height n H (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at hh
  have he : (shortDirs n H).card = ∑ h ∈ Icc 1 H, (shell n h).card := by exact_mod_cast hh
  rw [he]
  refine (sum_le_card_nsmul _ _ (9*H) (fun h hm =>
    (shell_card n h).trans (Nat.mul_le_mul_left 9 (mem_Icc.mp hm).2))).trans ?_
  rw [Nat.card_Icc,add_tsub_cancel_right,smul_eq_mul]
  exact le_of_eq (by ring)

theorem full_short (hn : 0 < n) : shortDirs n n = univ := by
  ext d
  simp [shortDirs,ht_le hn d]

theorem all_card (hn : 0 < n) : Fintype.card (Dir n) ≤ 9*n^2 := by
  rw [← card_univ,← full_short hn]
  exact short_card n n

theorem harmonic_dirs (n H : ℕ) (hp : 0 < H) :
    (∑ d ∈ shortDirs n H, 1/(ht d:ℝ)^2) ≤ 9*(logN H+1) := by
  rw [sum_by_height]
  have hh := mul_le_mul_of_nonneg_left
    (show ∑ h ∈ Icc 1 H, (h:ℝ)⁻¹ ≤ logN H+1 by
      linarith [(abs_le.mp (harmonic_error hp)).2]) (by norm_num : (0:ℝ) ≤ 9)
  rw [mul_sum] at hh
  refine le_trans (sum_le_sum ?_) hh
  intro h hm
  have h₀ : 0 < h := (mem_Icc.mp hm).1
  have he : (∑ d ∈ shell n h, 1/(ht d:ℝ)^2) = ∑ _d ∈ shell n h, 1/(h:ℝ)^2 := by
    exact sum_congr rfl (fun d hd => by rw [(mem_filter.mp hd).2])
  rw [he,sum_const,nsmul_eq_mul]
  have h₁ : ((shell n h).card:ℝ) ≤ 9*h := by exact_mod_cast shell_card n h
  refine (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ 1/(h:ℝ)^2)).trans_eq ?_
  field_simp
  ring

end
end RandomGrid.Scan
