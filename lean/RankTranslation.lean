import LoadOptimum

/-! A rank translation costs one endpoint error per step and a single displacement
penalty, independently of the translation length. -/
namespace Conditioning.Bridges
open Finset Real Decouple Stein Slices
noncomputable section
open scoped Classical
variable {α : Type*} [DecidableEq α] [Fintype α] {m K J B k S : ℕ}
variable {p a b c d t R δ A : ℝ}
variable (H : Finset (Finset α)) (r : Finset α → ℕ)
variable {G : Links α K} {w v : Score α}
variable {U : List (Finset α)} {F : Finset α} {f : ℕ → List ℕ → ℝ}

variable {H r} {q : ℕ}

theorem rank_increment (D : ListMoves H r m p a b c) {g : ℕ → ℝ} {M V : ℝ}
    (hM : 0 ≤ M) (hV : 0 ≤ V) (hg : ∀ i, |g i| ≤ M)
    (hd : ∀ i, |g (i+1) - g i| ≤ V) :
    |slice univ (m+1) (fun s => g (r s)) - slice univ (m+1) (fun s => g (r s+1))| ≤
      a*M + 2*b*V := by
  obtain ⟨P⟩ := D.family [] (by simp)
  let G := fun x : Option (Fin 0) → ℕ => g (x none)
  have hv : Slope (axes (Option (Fin 0))) none G V := by
    intro x
    simpa [G,axes] using hd (x none)
  have hs : ∀ i ∈ directions (List.finRange 0), Slope (axes (Option (Fin 0))) i G 0 := by
    simp [directions]
  have h₁ := moves_link P G M V 0 hM hV le_rfl (fun x => hg _) hv hs
  have h₂ := P.ordinary (move _ none 1 G) V 0 hV le_rfl (slope_move hv _)
    (fun i hi => slope_move (hs i hi) _)
  simp only [law,LinearMap.coe_mk,AddHom.coe_mk,G,move,axes,observe,tally,if_true,
    mul_zero,add_zero] at h₁ h₂
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

theorem rank_translation (D : ListMoves H r m p a b c) (j : ℕ)
    {g : ℕ → ℝ} (hg : ∀ i, |g i| ≤ 1) :
    |slice univ (m+1) (fun s => g (r s)) - slice univ (m+1) (fun s => g (r s+j))| ≤
      a*j + 4*b := by
  let G := fun i => ∑ l ∈ range j, g (i+l)
  have he (i : ℕ) : G (i+1) - G i = g (i+j) - g i := by
    have h := sum_range_succ' (fun l => g (i+l)) j
    rw [sum_range_succ] at h
    simp only [G,add_assoc,add_comm 1,add_zero] at h ⊢
    linarith only [h]
  have hb (i : ℕ) : |G i| ≤ j := by
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun _ _ => hg _)).trans_eq ?_)
    simp
  have hd (i : ℕ) : |G (i+1)-G i| ≤ 2 := by
    rw [he]
    exact (abs_sub ..).trans (by linarith only [hg (i+j),hg i])
  have h := rank_increment D (Nat.cast_nonneg _) (by norm_num : (0:ℝ) ≤ 2) hb hd
  rw [abs_sub_comm,← level_sub] at h ⊢
  simp only [he] at h
  exact h.trans_eq (by ring)

theorem periodic_sum (q i : ℕ) (g : ℕ → ℝ) :
    ∑ j ∈ range q, g ((i+j)%q) = ∑ j ∈ range q, g j := by
  induction i with
  | zero =>
    apply sum_congr rfl
    intro j hj
    rw [zero_add,Nat.mod_eq_of_lt (mem_range.mp hj)]
  | succ i ih =>
    have h := sum_range_succ' (fun j => g ((i+j)%q)) q
    rw [sum_range_succ,ih,Nat.add_mod_right,add_zero] at h
    simp only [Nat.succ_eq_add_one,add_assoc,add_comm 1]
    linarith only [h]

end
end Conditioning.Bridges
