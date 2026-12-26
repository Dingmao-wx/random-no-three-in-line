import ArrivalDamage

/-! Row sums suffice for the expected loss of isolates at a uniform vacancy. -/
namespace Conditioning.Bridges
open Finset Real Decouple Stein Slices
noncomputable section
variable {α : Type*} [DecidableEq α] [Fintype α] {p : ℝ}
variable {m K : ℕ} (H : Finset (Finset α))

variable (G : Links α K)
def row (y : α) := ∑ z, ((G.nbr y z).card:ℝ)
def column (z : α) (s : Finset α) := ∑ y ∈ iso H s, ((G.nbr y z).card:ℝ)
def risk (s : Finset α) := ∑ z ∈ s, column H G z s

theorem risk_cover (hd : Detects H G (white α)) (s : Finset α) :
    damage H (white α) s ≤ risk H G s := by
  refine (damage_cover H G (white α) hd s).trans_eq ?_
  rw [mul_sum,risk]
  unfold column
  rw [sum_comm (s := s)]
  have hk : (0:ℝ) < K := by exact_mod_cast G.pos
  apply sum_congr rfl
  intro y _
  simp only [witnessScore,Score.incoming,white,sum_const,nsmul_eq_mul,mul_one,div_eq_mul_inv,
    ← sum_mul]
  rw [← div_eq_mul_inv,mul_div_cancel₀ _ hk.ne']

omit [Fintype α] in
theorem column_put (z : α) (s : Finset α) :
    column H G z (insert z s) ≤ column H G z s := by
  have hs : iso H (insert z s) ⊆ insert z (iso H s) := by
    intro y hy
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hy
    rcases mem_insert.mp ha with he|he
    · exact mem_insert.mpr (.inl he)
    exact mem_insert_of_mem (mem_sdiff.mpr ⟨he,fun h => hb (core_mono H (subset_insert ..) h)⟩)
  unfold column
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.cast_nonneg _)).trans_eq ?_
  by_cases hz : z ∈ iso H s
  · rw [insert_eq_of_mem hz]
  rw [sum_insert hz,G.empty,card_empty,Nat.cast_zero,zero_add]

theorem risk_three : Three (risk H G) := by
  let f := fun (z y : α) (s : Finset α) =>
    (freeWeight H univ).val y s * ((G.nbr y z).card:ℝ)
  have he : risk H G = fun s => ∑ z, ∑ y, mark {z,y} (f z y) s := by
    funext s
    have ha (z y : α) : mark {z,y} (f z y) s =
        if z ∈ s then (if y ∈ iso H s then ((G.nbr y z).card:ℝ) else 0) else 0 := by
      by_cases hy : y ∈ s
      · by_cases hz : z ∈ s <;> simp [mark,insert_subset_iff,hz,hy,f,freeWeight,
          insert_eq_of_mem hy,ite_mul]
      have hn : y ∉ iso H s := fun h => hy (mem_sdiff.mp h).1
      simp [mark,insert_subset_iff,hy,hn]
    have hb (z : α) : (∑ y, mark {z,y} (f z y) s) =
        if z ∈ s then column H G z s else 0 := by
      by_cases hz : z ∈ s <;> simp [ha,hz,column,← sum_filter]
    simp [hb,risk,← sum_filter]
  rw [he]
  refine three_sum univ (fun z s => ∑ y, mark {z,y} (f z y) s) fun z _ => ?_
  refine three_sum univ (fun y => mark {z,y} (f z y)) fun y _ => ?_
  refine three_mark ?_ (fun _ => mul_nonneg ((freeWeight H univ).pos ..)
    (Nat.cast_nonneg _)) ?_
  · have h := card_insert_le z ({y} : Finset α)
    rw [card_singleton] at h
    omega
  exact fun _ _ h => mul_le_mul_of_nonneg_right ((freeWeight H univ).anti y h) (Nat.cast_nonneg _)

theorem risk_mean (hp : 0 ≤ p) (hu : p ≤ 1) {R : ℝ} (hr : ∀ y, row G y ≤ R) :
    avg p univ (risk H G) ≤ p * (R * (freeWeight H univ).total p) := by
  have ha (s : Finset α) : risk H G s = ∑ z, mark {z} (column H G z) s := by
    simp [risk,mark,← sum_filter]
  have hb : avg p univ (risk H G) =
      p * avg p univ (fun s => ∑ z, column H G z (insert z s)) := by
    have he (u : α → Finset α → ℝ) :
        avg p univ (fun s => ∑ z, u z s) = ∑ z, avg p univ (u z) := by
      simp only [avg,mul_sum]
      exact sum_comm
    simp_rw [show risk H G = fun s => ∑ z, mark {z} (column H G z) s from funext ha]
    rw [he (fun z => mark {z} (column H G z)),he (fun z s => column H G z (insert z s)),mul_sum]
    exact sum_congr rfl fun z hz => force_one hz _ _
  have hc : R * (freeWeight H univ).total p =
      avg p univ (fun s => R * (freeWeight H univ).incoming s) := by
    rw [← Score.incoming_mean]
    simp only [avg,mul_sum,mul_left_comm R]
  rw [hb,hc]
  refine mul_le_mul_of_nonneg_left (avg_mono hp hu fun s _ => ?_) hp
  refine (sum_le_sum (fun z _ => column_put H G z s)).trans ?_
  unfold column
  rw [sum_comm,all_in,mul_comm,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum (fun y _ => hr y)

theorem ordinary_damage (h : Central α p m) (hd : Detects H G (white α))
    {R : ℝ} (hr : ∀ y, row G y ≤ R) :
    slice univ m (damage H (white α)) ≤ 27648 * (p * (R * (freeWeight H univ).total p)) :=
  (level_mono (fun s _ => risk_cover H G hd s)).trans ((three_slice h (risk_three H G)).trans
    (mul_le_mul_of_nonneg_left (risk_mean H G h.hp (by linarith [h.hu]) hr) (by norm_num)))

end
end Conditioning.Bridges
