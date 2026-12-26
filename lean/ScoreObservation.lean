import ScoreResidual

/-! From a comparison for the residual to a comparison given the original statistic. -/
namespace Conditioning.Stein
open Finset Real Decouple
noncomputable section
variable {α β : Type*} [DecidableEq α] [Fintype α] {p : ℝ}
  (H : Finset (Finset α)) (w : Score α)

def penalty (L K μ σ F : ℝ) := (2*K*(3*σ+1) + 4*F + 8*μ)/L

theorem count_radius (hp : 0 ≤ p) (hu : p ≤ 1) :
    ∃ j : ℕ, avg p univ (fun s => |isolatedCount H s - j|) ≤ isoSD H p + 1 := by
  let μ := avg p univ (isolatedCount H)
  have hm : 0 ≤ μ := by
    have h := avg_mono hp hu (v := univ) (f := fun _ => 0) (g := isolatedCount H)
      (fun _ _ => Nat.cast_nonneg _)
    rwa [avg_const] at h
  let j := ⌊μ⌋₊
  have hj : |μ - j| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le hm))]
    linarith [Nat.lt_floor_add_one μ]
  refine ⟨j,?_⟩
  have h : avg p univ (fun s => |isolatedCount H s - j|) ≤
      avg p univ (fun s => |isolatedCount H s - μ| + 1) :=
    avg_mono hp hu fun s _ => (abs_sub_le _ μ _).trans (add_le_add le_rfl hj)
  have he := avg_linear p univ 1 1 (fun s => |isolatedCount H s - μ|) (fun _ => 1)
  simp only [one_mul,avg_const] at he
  rw [he] at h
  exact h.trans (add_le_add (avg_rms hp hu (fun s => isolatedCount H s - μ)) le_rfl)

theorem scored_transfer (hp : 0 ≤ p) (hu : p ≤ 1) (hl : 0 < w.total p)
    {r m : Finset α → ℕ} (he : ∀ s, r s + (iso H s).card = m s)
    {V : Finset α → β} (D : β → ℕ) (hd : ∀ s, D (V s) = (iso H s).card)
    {Q : (β → ℝ) → ℝ} (hq : ∀ g, (∀ v, |g v| ≤ 1) → |Q g| ≤ 1)
    {e : ℝ} (hc : Comparison p r V Q e) :
    Comparison p m V Q (5*e + penalty (w.total p) (w.cost p)
      (avg p univ (isolatedCount H)) (isoSD H p) (w.defect p m)) := by
  obtain ⟨j,hj⟩ := count_radius H hp hu
  have ht := transfer_sum hp hu hc (residual_shift H w hp hu hl he) D j hq
  simp only [hd] at ht
  simp only [he] at ht
  intro h hh
  refine (ht h hh).trans (add_le_add le_rfl ?_)
  have hn : 0 ≤ w.cost p / w.total p := by unfold Score.cost; positivity
  refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hj hn) le_rfl)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  unfold penalty
  ring

theorem hypergraph_observation (hp : 0 ≤ p) (hu : p ≤ 1) (hl : 0 < w.total p)
    {m : Finset α → ℕ} (he : ∀ s, m (core H s) + (iso H s).card = m s)
    {μ : ℝ} (hm : 0 < μ) (hi : avg p univ (isolatedCount H) = μ) :
    Comparison p m (fun s => (iso H s).card) (mean μ)
      (5 * (6 / √μ * (rms p (fun s => μ - potential H univ p s) + 2*p*μ)) +
       penalty (w.total p) (w.cost p) μ (isoSD H p) (w.defect p m)) := by
  have hf : Invariant H univ (fun s => m (core H s)) :=
    fun _ _ _ hx => congrArg m (insert_core H hx)
  have ha : avg p univ (fun s => (number H univ s:ℝ)) = μ := by
    simpa only [number,univ_inter,isolatedCount] using hi
  have hb : Comparison p (fun s => m (core H s)) (fun s => (iso H s).card) (mean μ)
      (6 / √μ * (rms p (fun s => μ - potential H univ p s) + 2*p*μ)) := by
    intro h hh
    simpa only [jointGap,number,univ_inter,rms] using core_comparison H univ hp hu hm ha hf hh
  have hs := scored_transfer H w hp hu hl (r := fun s => m (core H s)) he id
    (fun _ => rfl) (fun _ hh => mean_le hm hh) hb
  rwa [hi] at hs

end
end Conditioning.Stein
