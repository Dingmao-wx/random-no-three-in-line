import RankCertificate

/-! The price of failed insertions uses only the expected rank. -/
namespace Conditioning.Stein
open Finset Real Decouple
noncomputable section
variable {α : Type*} [DecidableEq α] [Fintype α] {p : ℝ} {K : ℕ}

variable (w : Score α) (m : Finset α → ℕ)

def rankMean (p : ℝ) := avg p univ (fun s => (m s:ℝ))

def blockCost (K : ℕ) (p b : ℝ) :=
  p * (w.total p + K * (rankMean m p * b +
    (Fintype.card α:ℝ) * (p * secondBudget w p) / b))

theorem rank_loss (G : Links α K) (hc : Certified G w m) (hp : 0 ≤ p) (hu : p ≤ 1)
    {b : ℝ} (hb : 0 < b) : w.defect p m ≤ blockCost w m K p b := by
  have he : w.defect p m = p * avg p univ (lost w m) := by
    simp only [Score.defect,Score.step,Score.mass,lost,avg,mul_sum,mul_assoc,mul_left_comm p]
  rw [he,blockCost]
  refine mul_le_mul_of_nonneg_left ?_ hp
  let f := fun s => (m s:ℝ) * b + loadSum G w s / b
  have ht : avg p univ (lost w m) ≤ avg p univ (fun s => w.incoming s + K * f s) := by
    apply avg_mono hp hu
    intro s _
    obtain ⟨T,hs,hT,he⟩ := lost_cover G w m hc s
    have ha := cut_load G w s T hs hb
    rw [hT] at ha
    exact he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)))
  have hh := avg_linear p univ 1 K w.incoming f
  simp only [one_mul,w.incoming_mean] at hh
  have hf : avg p univ f = rankMean m p * b + avg p univ (loadSum G w) / b := by
    simp only [f,rankMean,avg,mul_add,sum_add_distrib,div_eq_mul_inv,sum_mul,mul_assoc]
  rw [hh,hf] at ht
  exact ht.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (div_le_div_of_nonneg_right (witness_average G w hp hu) hb.le)) (Nat.cast_nonneg _)))

theorem certified_observation (G : Links α K) (hc : Certified G w m) (hp : 0 ≤ p) (hu : p ≤ 1)
    (hl : 0 < w.total p) {b : ℝ} (hb : 0 < b)
    (H : Finset (Finset α)) (he : ∀ s, m (core H s) + (iso H s).card = m s)
    {μ : ℝ} (hm : 0 < μ) (hi : avg p univ (isolatedCount H) = μ) :
    Comparison p m (fun s => (iso H s).card) (mean μ)
      (5 * (6 / √μ * (rms p (fun s => μ - potential H univ p s) + 2*p*μ)) +
       penalty (w.total p) (w.cost p) μ (isoSD H p) (blockCost w m K p b)) := by
  intro h hh
  refine (hypergraph_observation H w hp hu hl he hm hi h hh).trans (add_le_add le_rfl ?_)
  exact div_le_div_of_nonneg_right (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (rank_loss w m G hc hp hu hb) (by norm_num))) le_rfl) hl.le

end
end Conditioning.Stein
