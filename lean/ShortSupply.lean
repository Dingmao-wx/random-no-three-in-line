import ShortDegree

/-! A logarithmically growing, spatially uniform supply of released pairs. -/
namespace Conditioning.Square
open Finset Real Filter Topology RandomGrid RandomGrid.Scan Decouple Stein
noncomputable section
open scoped Classical
variable {n : ℕ} {p c C d μ : ℝ} {x y : Point n} (K : ℕ)

theorem trunc_sum (x : Point n) :
    (∑ z ∈ univ.erase x, truncSteps K x z) = ∑ d ∈ Icc 2 K,
      d.totient * ((residues d x.1).card * (residues d x.2).card - 1) := by
  unfold truncSteps
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  have hf : (univ.erase x).filter (fun z => d ∣ steps x z) =
      (residues d x.1 ×ˢ residues d x.2).erase x := by
    ext z
    simp only [mem_filter,mem_erase,mem_univ,and_true,residues_iff]
  have hx : x ∈ residues d x.1 ×ˢ residues d x.2 := by
    simp [residues,Nat.ModEq]
  rw [← sum_filter,hf,sum_const,card_erase_of_mem hx,card_product,nsmul_eq_mul,
    Nat.cast_id,mul_comm]

theorem trunc_error (x : Point n) (hk : K ≤ n) :
    |(↑(∑ z ∈ univ.erase x, truncSteps K x z) : ℝ) - (n:ℝ)^2 * totientProfile K| ≤ 2*(n:ℝ)^2 := by
  rw [trunc_sum,Nat.cast_sum,totientProfile,
    mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ Icc 2 K, 2*(n:ℝ) := by
      apply sum_le_sum
      intro d hd
      obtain ⟨hd,hn⟩ := mem_Icc.mp hd
      have hp : 0 < d := by omega
      rw [Nat.cast_mul,show (n:ℝ)^2 * ((d.totient:ℝ)/(d:ℝ)^2) =
        (d.totient:ℝ) * ((n:ℝ)/d)^2 by rw [div_pow]; ring,
        ← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      have ht : (d.totient:ℝ) ≤ d := by exact_mod_cast Nat.totient_le d
      refine (mul_le_mul ht (rectangle_error x hp (hn.trans hk)) (abs_nonneg _) (by positivity)).trans_eq ?_
      field_simp
    _ ≤ 2*(n:ℝ)^2 := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Icc]
      have h : ((K+1-2:ℕ):ℝ) ≤ n := by exact_mod_cast (show K+1-2 ≤ n by omega)
      exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 2*(n:ℝ))).trans_eq (by ring)

theorem released_lower (x : Point n) (hk : 0 < K) (hn : K ≤ n) :
    (n:ℝ)^2 * (6/π^2 * log (K:ℝ) - 12) ≤ released (K^2) x := by
  let g := fun L : Finset (Point n) => ∑ z ∈ L, truncSteps K x z
  have hl : (∑ L ∈ longLines (K^2) x, (g L:ℝ)) ≤ 9*(n:ℝ)^2 := by
    calc
      _ ≤ (∑ L ∈ longLines (K^2) x, (L.card:ℝ)) * (↑(K^2):ℝ) := by
        rw [sum_mul]
        refine sum_le_sum fun L _ => ?_
        have h := sum_le_card_nsmul L (truncSteps K x) (K^2) (fun z _ => trunc_max K x z)
        rw [smul_eq_mul] at h
        exact_mod_cast h
      _ ≤ _ := (le_div_iff₀ (by positivity : (0:ℝ) < ↑(K^2))).mp
        (long_population _ x (by positivity))
  have hs : (∑ L ∈ shortLines (K^2) x, g L) ≤ released (K^2) x :=
    sum_le_sum fun _ h => trunc_line K hn (mem_filter.mp h).1
  have ht : (∑ z ∈ univ.erase x, truncSteps K x z) =
      (∑ L ∈ longLines (K^2) x, g L) + ∑ L ∈ shortLines (K^2) x, g L := by
    obtain ⟨he,hd⟩ := partition x
    rw [← he,sum_biUnion (by intro A ha B hb hne; exact hd A ha B hb hne),
      longLines,shortLines,sum_filter_add_sum_filter_not]
    rfl
  have he := (abs_le.mp (trunc_error K x hn)).1
  rw [ht,Nat.cast_add] at he
  rw [← Nat.cast_sum] at hl
  linarith only [he,hl,(Nat.cast_le.mpr hs : (↑(∑ L ∈ shortLines (K^2) x, g L):ℝ) ≤ released (K^2) x),
    mul_le_mul_of_nonneg_left (abs_le.mp (totient_error hk)).1 (sq_nonneg (n:ℝ))]

theorem released_upper (x : Point n) :
    (released K x:ℝ) ≤ K*(n:ℝ)^2 := by
  have hl : (∑ L ∈ shortLines K x, (L.card:ℝ)) ≤ (n:ℝ)^2 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)).trans
      ((line_total x).le.trans (sub_le_self _ (by norm_num)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg K))
  rw [released,Nat.cast_sum,mul_sum]
  refine sum_le_sum fun L h => ?_
  have hk : (L.card:ℝ) ≤ K := Nat.cast_le.mpr (le_of_not_gt (mem_filter.mp h).2)
  rw [Nat.cast_choose_two]
  nlinarith [Nat.cast_nonneg (α := ℝ) L.card]

end
end Conditioning.Square
