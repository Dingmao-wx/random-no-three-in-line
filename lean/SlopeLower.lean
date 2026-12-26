import BandUniform

/-! Lower bounds for opposite-ray pairs down to the corner diagonal. -/
namespace Conditioning.Square
open Finset Real Filter Topology RandomGrid
noncomputable section

variable {n a b A B u : ℕ}

theorem div_half (hu : 0 < u) (ha : u ≤ a) :
    (a:ℝ)/u/2 ≤ (↑(a/u:ℕ):ℝ) := by
  have h : (1:ℝ) ≤ (↑(a/u:ℕ):ℝ) := by exact_mod_cast Nat.div_pos ha hu
  linarith [div_close a hu]

theorem shallow_lower (hu : 2 ≤ u) (hua : u ≤ a) (hab : a ≤ b)
    (hbB : b ≤ B) (hBA : B ≤ A) (han : a ≤ n) :
    (a:ℝ)*B/4 * phiTerm u ≤ slopeRow a b A B n u := by
  have hp : 0 < u := by omega
  have hsub : (range u).filter u.Coprime ⊆ Ico 0 (n+1) := by
    intro h hh
    have := mem_range.mp (mem_filter.mp hh).1
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  calc
    _ = ∑ _h ∈ (range u).filter u.Coprime, (a:ℝ)/u/2 * ((B:ℝ)/u/2) := by
      rw [sum_const,nsmul_eq_mul,← Nat.totient_eq_card_coprime,phiTerm]
      ring
    _ ≤ ∑ h ∈ (range u).filter u.Coprime, slopeTerm a b A B u h := by
      apply sum_le_sum
      intro h hh
      obtain ⟨hr,hc⟩ := mem_filter.mp hh
      have hhu := (mem_range.mp hr).le
      have hh' : 0 < h := by
        by_contra! hz
        rw [show h = 0 by omega,Nat.coprime_zero_right] at hc
        omega
      rw [slopeTerm,if_pos hc]
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · refine (div_half hp hua).trans ?_
        exact_mod_cast le_min le_rfl ((Nat.le_div_iff_mul_le hh').mpr
          ((Nat.mul_le_mul_left _ hhu).trans ((Nat.div_mul_le_self a u).trans hab)))
      · refine (div_half hp (by omega : u ≤ B)).trans ?_
        exact_mod_cast le_min (Nat.div_le_div_right hBA) ((Nat.le_div_iff_mul_le hh').mpr
          ((Nat.mul_le_mul_left _ hhu).trans (Nat.div_mul_le_self B u)))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => term_nonneg ..)

theorem slope_nonneg (a b A B n : ℕ) : 0 ≤ slopes a b A B n :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => term_nonneg ..

theorem shallow_total (hab : a ≤ b) (hbB : b ≤ B) (hBA : B ≤ A) (han : a ≤ n) :
    (a:ℝ)*B/4 * totientProfile a ≤ slopes a b A B n := by
  rw [totientProfile,mul_sum]
  refine (sum_le_sum (fun u hu => shallow_lower (mem_Icc.mp hu).1 (mem_Icc.mp hu).2
    hab hbB hBA han)).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (by decide : 1 ≤ 2) le_rfl)
    (fun _ _ _ => sum_nonneg fun _ _ => term_nonneg ..)

theorem quarter_density : (1:ℝ)/4 ≤ 6/π^2 := by
  rw [le_div_iff₀ (by have := Real.pi_pos; positivity)]
  nlinarith [Real.pi_pos,Real.pi_lt_four]

theorem slope_baseline (ha : 0 < a) (hab : a ≤ b) (hbB : b ≤ B) (hBA : B ≤ A)
    (hn : A ≤ n) (hB : (n:ℝ) ≤ 3*B) (hl : 16 ≤ log (n:ℝ))
    (hla : log (n:ℝ)/2 ≤ log (a:ℝ)) :
    (a:ℝ)*n*log (n:ℝ)/192 ≤ slopes a b A B n := by
  have h := mul_le_mul quarter_density hla (by linarith) (by have := Real.pi_pos; positivity)
  have ht : log (n:ℝ)/16 ≤ totientProfile a := by
    linarith [(abs_le.mp (totient_error ha)).1]
  refine le_trans ?_ (shallow_total hab hbB hBA (by omega) (n := n))
  have hm := mul_le_mul (mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg (α := ℝ) a))
    ht (by linarith) (by positivity)
  linarith

theorem slope_enhanced (ha : 0 < a) (hab : a ≤ b) (hbB : b ≤ B) (hBA : B ≤ A)
    (hn : A ≤ n) (hB : (n:ℝ) ≤ 3*B) (hl : 16 ≤ log (n:ℝ))
    (hla : log (n:ℝ)/2 ≤ log (a:ℝ)) {l : ℝ} (he : 2048 ≤ l)
    (hk : l/2 ≤ log (↑(b/a:ℕ):ℝ)) :
    (a:ℝ)*n*log (n:ℝ)*l/192 ≤ slopes a b A B n := by
  have h := mul_le_mul quarter_density hla (by linarith) (by have := Real.pi_pos; positivity)
  have h₁ := mul_le_mul h hk (by linarith) (by linarith)
  have hm := mul_le_mul (mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg (α := ℝ) a))
    h₁ (by have : 0 < l := by linarith
           have : 0 < log (n:ℝ) := by linarith
           positivity) (by positivity)
  have h₂ := (abs_le.mp (slope_error ha hab (by omega : b ≤ n) hBA hn)).1
  have h₃ := mul_le_mul_of_nonneg_left (show 11*(1+log (n:ℝ)) ≤ log (n:ℝ)*l/64 by
    nlinarith) (show (0:ℝ) ≤ a*(n:ℝ) by positivity)
  linarith

def nearLeft (x : Point n) : Prop :=
  x.1.val ≤ otherSide x.1 ∧ x.1.val ≤ x.2.val ∧ x.1.val ≤ otherSide x.2

def along (x : Point n) := min x.2.val (otherSide x.2)
def across (x : Point n) := max x.2.val (otherSide x.2)

theorem near_distances {x : Point n} (hx : nearLeft x) (hn : 3 ≤ n) :
    x.1.val ≤ along x ∧ along x ≤ across x ∧ across x ≤ otherSide x.1 ∧
    otherSide x.1 ≤ n ∧ (n:ℝ) ≤ 3*across x := by
  unfold nearLeft otherSide at hx
  unfold along across otherSide
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  exact_mod_cast (show n ≤ 3 * max x.2.val (n-1-x.2.val) by omega)

theorem cross_dominates (x : Point n) :
    slopes x.1.val (along x) (otherSide x.1) (across x) n ≤ (crossPairs x:ℝ) := by
  rw [cross_exact,oppositeModel,along,across]
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  rcases le_total x.2.val (otherSide x.2) with h|h
  · rw [min_eq_left h,max_eq_right h]
    exact le_add_of_nonneg_right (slope_nonneg ..)
  · rw [min_eq_right h,max_eq_left h]
    exact le_add_of_nonneg_left (slope_nonneg ..)

theorem near_turn (x : Point n) :
    nearLeft x ∨ nearLeft (turn x) ∨ nearLeft (turn (turn x)) ∨
      nearLeft (turn (turn (turn x))) := by
  simp only [nearLeft,turn,Equiv.coe_fn_mk,Fin.rev_rev,otherSide,Fin.val_rev]
  omega

end
end Conditioning.Square
