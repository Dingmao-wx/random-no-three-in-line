import LongVariance

/-! Every point has many collinear pairs on lines with bounded population. -/
namespace Conditioning.Square
open Finset Real Filter Topology RandomGrid RandomGrid.Scan Decouple Stein
noncomputable section
open scoped Classical
variable {n : ℕ} {p c C d μ : ℝ} {x y : Point n} (K : ℕ)

def released (x : Point n) := ∑ L ∈ shortLines K x, L.card.choose 2

theorem shell_linear (n H : ℕ) :
    (∑ d ∈ shortDirs n H, (n:ℝ)/ht d) ≤ 9*(n:ℝ)*H := by
  rw [sum_by_height]
  calc
    _ ≤ ∑ _ ∈ Icc 1 H, 9*(n:ℝ) := by
      apply sum_le_sum
      intro h hh
      have hp : 0 < h := (mem_Icc.mp hh).1
      have he : (∑ d ∈ shell n h, (n:ℝ)/ht d) = ∑ _d ∈ shell n h, (n:ℝ)/h :=
        sum_congr rfl (fun d hd => by rw [(mem_filter.mp hd).2])
      rw [he,sum_const,nsmul_eq_mul]
      have hc : ((shell n h).card:ℝ) ≤ 9*h := by exact_mod_cast shell_card n h
      have hh' : 0 ≤ (n:ℝ)/h := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      refine (mul_le_mul_of_nonneg_right hc hh').trans_eq ?_
      field_simp; ring
    _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.card_Icc,add_tsub_cancel_right,mul_comm]


set_option maxHeartbeats 500000 in
theorem long_population (x : Point n) (hk : 0 < K) :
    (∑ L ∈ longLines K x, (L.card:ℝ)) ≤ 9*(n:ℝ)^2/K := by
  let f := fun k : ℕ => if K < k then (k:ℝ) else 0
  have hf (k : ℕ) : 0 ≤ f k := by unfold f; split <;> positivity
  have hh : (∑ L ∈ longLines K x, (L.card:ℝ)) = ∑ L ∈ linesAt x, f L.card := by
    rw [longLines,sum_filter]
  rw [hh]
  refine (moment_transfer x f hf).trans ?_
  have he : (∑ d : Dir n, f (blockAt x d).card) =
      ∑ d ∈ shortDirs n (n/K), f (blockAt x d).card := by
    refine (sum_subset (subset_univ _) fun d _ hd => ?_).symm
    refine if_neg fun h => hd (mem_filter.mpr ⟨mem_univ _,?_⟩)
    have hl : (K:ℝ) ≤ (n:ℝ)/ht d := (Nat.cast_le.mpr h.le).trans (block_length x d)
    rw [le_div_iff₀ (by exact_mod_cast ht_pos d),mul_comm] at hl
    exact (Nat.le_div_iff_mul_le hk).mpr (by exact_mod_cast hl)
  rw [he]
  calc
    _ ≤ ∑ d ∈ shortDirs n (n/K), (n:ℝ)/ht d := by
      apply sum_le_sum
      intro d _
      unfold f
      split
      · exact block_length x d
      · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    _ ≤ _ := shell_linear n (n/K) |>.trans (by
      have hm : (↑(n/K):ℝ) ≤ (n:ℝ)/K := Nat.cast_div_le
      exact (mul_le_mul_of_nonneg_left hm (mul_nonneg (by norm_num : (0:ℝ) ≤ 9) (Nat.cast_nonneg n))).trans_eq (by ring))

def truncSteps (x z : Point n) :=
  ∑ d ∈ Icc 2 K, if d ∣ steps x z then d.totient else 0

theorem trunc_max (x z : Point n) : truncSteps K x z ≤ K^2 := by
  refine (sum_le_card_nsmul _ _ K (fun d hd => ?_)).trans ?_
  · split
    · exact (Nat.totient_le d).trans (mem_Icc.mp hd).2
    · omega
  rw [smul_eq_mul,Nat.card_Icc,sq]
  exact Nat.mul_le_mul_right _ (by omega)

theorem trunc_line (hk : K ≤ n) {L : Finset (Point n)} (hl : L ∈ linesAt x) :
    (∑ z ∈ L, truncSteps K x z) ≤ L.card.choose 2 := by
  have he := split_line hl (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] at he
  calc
    _ ≤ ∑ z ∈ L, (middle x z).card := by
      refine sum_le_sum fun z hz => ?_
      have hx : z ≠ x := by
        obtain ⟨y,_,rfl⟩ := mem_image.mp hl
        exact (on_line.mp hz).1
      rw [middle_card hx,totient_steps hx]
      exact sum_le_sum_of_subset_of_nonneg
        (fun d hd => mem_Icc.mpr ⟨(mem_Icc.mp hd).1,(mem_Icc.mp hd).2.trans hk⟩)
        (fun _ _ _ => Nat.zero_le _)
    _ ≤ _ := by
      rw [ray_pairs hl,he,choose_split]
      exact Nat.le_add_right ..

end
end Conditioning.Square
