import ScaleAlgebra

/-! A common parameter budget for the rank and count coordinates. -/
namespace Conditioning.Bridges
open Filter Topology
open Finset Real Decouple Stein Slices Square RandomGrid
noncomputable section
open scoped Classical
variable {n K m : ℕ} {p : ℝ}
variable {c C d a b : ℝ} {U : Regions n} {R : Finset (Point n)}
variable {f : ℕ → List ℕ → ℝ}
variable {s S k B : ℕ} {δ A : ℝ}
variable {Y X : ℝ}

def allMean (n : ℕ) (p : ℝ) := regionMean (univ : Finset (Point n)) p

theorem below_all (R : Finset (Point n)) (hp : 0 < p) (hu : p ≤ 1/2) :
    regionMean R p ≤ allMean n p := by
  rw [allMean,region_mean,region_mean]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => (siteProb_pos x hp hu).le)

theorem ordinary_scaled (hn : 0 < n) (hd : 0 < d) (hC : d ≤ C)
    (hq : rate (Point n) m ≤ 2*(d/n)) (hB : 1 ≤ (B:ℝ)) (hb : log (n:ℝ)+1 ≤ B)
    (hμ : 0 ≤ allMean n (d/n))
    (hx : 2048 * allMean n (d/n) * (B:ℝ)^2 ≤ n*X) :
    ordinaryCount (triples n) m (d/n) (rowBound n) * B ≤
      (n:ℝ)*X*(1+497664*C^2) := by
  have hq' : rate (Point n) m ≤ 2*(C/n) := hq.trans (by gcongr)
  have hh : 0 ≤ log (n:ℝ)+1 := by
    have := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
    positivity
  have hc := hd.trans_le hC
  rw [ordinaryCount,free_total,rowBound]
  change (2048*allMean n (d/n) + rate (Point n) m *
    (27648*(d/n*(9*(log (n:ℝ)+1)*(n:ℝ)^2*allMean n (d/n)))))*B ≤ _
  rw [add_mul,mul_add ((n:ℝ)*X),mul_one]
  apply add_le_add
  · exact le_trans (mul_le_mul_of_nonneg_left (by nlinarith : (B:ℝ) ≤ (B:ℝ)^2)
      (by positivity)) hx
  calc
    _ ≤ 2*(C/n)*(27648*(C/n*(9*(B:ℝ)*(n:ℝ)^2*allMean n (d/n))))*B := by gcongr
    _ = allMean n (d/n)*(B:ℝ)^2*(497664*C^2) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by linarith only [hx,show 0 ≤ allMean n (d/n)*(B:ℝ)^2 by positivity]) (by positivity)

set_option maxHeartbeats 600000 in
theorem grid_cutoffs {w : Score (Point n)}
    (hn : 0 < n) (hd : 0 < d) (hC : d ≤ C) (hμ : 0 ≤ allMean n (d/n))
    (hl : 0 < w.total (d/n)) (hg : 2*allMean n (d/n) ≤ w.total (d/n))
    (hv : secondBudget w (d/n) ≤ 3*(w.total (d/n))^2)
    (hq : rate (Point n) m ≤ 2*(d/n)) (hB : 0 < B) (hb : log (n:ℝ)+1 ≤ B)
    (hX : 0 ≤ X) (hY : 0 < Y)
    (hx : 2048 * allMean n (d/n) * (B:ℝ)^2 ≤ n*X)
    (hr : 1024 * avg (d/n) univ (height (M (n := n))) ≤ n*X)
    (ho : (n:ℝ)*X*(1+497664*C^2) ≤ δ^2*(m+1:ℝ))
    (ha : 4*C*((K^2:ℕ):ℝ)*(X*Y+82944*C/Y) ≤ δ^2) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      rankPrice (triples n) M w (K^2) m (d/n) a ≤ δ^2 ∧
      isolatePrice (triples n) w (K^2) m (d/n) (rowBound n) b * B ≤ δ^2 := by
  have hc := hd.trans_le hC
  have hq' : rate (Point n) m ≤ 2*C/n := by rw [mul_div_assoc]; exact hq.trans (by gcongr)
  have hh : (Fintype.card (Point n):ℝ) * (d/n * secondBudget w (d/n)) ≤
      C*n*(3*(w.total (d/n))^2) := by
    rw [← mul_assoc,← center,grid_center,show (n:ℝ)^2*(d/n) = d*n by field_simp; ring]
    exact (mul_le_mul_of_nonneg_left hv (by positivity)).trans (by gcongr)
  have hgap : w.total (d/n) ≤ 2*gap (triples n) w (d/n) := by
    rw [gap,free_total]
    unfold allMean at hg
    linarith
  have H (T x : ℝ) (hT : 0 < T) (ht : x*T^2 ≤ n*X) :=
    cutoff_bound (Nat.cast_pos.mpr hn) hl hgap (Nat.cast_nonneg _) hc
      (rate_nn _ _) hq' hh hT hY hX ht ha
  refine ⟨w.total (d/n)*1*Y,w.total (d/n)*B*Y,by positivity,by positivity,?_,?_⟩
  · refine max_le (sq_nonneg _) (max_le ?_ ?_)
    · have hh' := H 1 (1024 * avg (d/n) univ (height (M (n := n)))) one_pos (by rw [one_pow,mul_one]; exact hr)
      rw [mul_one] at hh'
      exact hh'
    · apply (div_le_iff₀ (by positivity : 0 < (m:ℝ)+1)).mpr
      exact hr.trans ((le_mul_of_one_le_right (by positivity)
        (by nlinarith [sq_nonneg C] : 1 ≤ 1+497664*C^2)).trans ho)
  · unfold isolatePrice
    rw [max_mul_of_nonneg _ _ (Nat.cast_nonneg _),zero_mul,
      max_mul_of_nonneg _ _ (Nat.cast_nonneg _),free_total]
    refine max_le (sq_nonneg _) (max_le (H B _ (by positivity) hx) ?_)
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < (m:ℝ)+1)]
    exact (ordinary_scaled hn hd hC hq (by exact_mod_cast hB) hb hμ hx).trans ho

end
end Conditioning.Bridges
