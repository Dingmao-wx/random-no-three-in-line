import RegionalProduct
import PoissonAtom

/-! Poisson smoothing of the optimum, including uniform local errors. -/
namespace Conditioning.Square
open Finset Real Filter Topology RandomGrid RandomGrid.Scan Decouple Stein
noncomputable section
open scoped Classical
variable {n : ℕ} {p c C d μ : ℝ} {x y : Point n}

def residual (s : Finset (Point n)) := M (core (triples n) s)

theorem residual_invariant (R : Finset (Point n)) :
    Invariant (triples n) R residual := by
  intro s x _ hx
  unfold residual
  rw [insert_core _ hx]

theorem optimum_sum (s : Finset (Point n)) :
    residual s + number (triples n) univ s = M s := by
  simpa only [number,univ_inter,residual] using (grid_maximum s).symm

def mixedMean (n : ℕ) (p : ℝ) (g : ℕ → ℝ) :=
  avg p (univ : Finset (Point n)) fun s =>
    Stein.mean (regionMean (univ : Finset (Point n)) p) (fun j => g (residual s + j))

def optimumMean (n : ℕ) (p : ℝ) (g : ℕ → ℝ) :=
  avg p (univ : Finset (Point n)) (fun s => g (M s))

theorem optimum_gap (n : ℕ) (p : ℝ) (g : ℕ → ℝ) :
    optimumMean n p g - mixedMean n p g =
      jointGap (triples n) univ p (regionMean (univ : Finset (Point n)) p)
        residual (fun r i => g (r+i)) := by
  simp only [optimumMean,mixedMean,jointGap,optimum_sum]

theorem optimum_smoothing (hn : 0 < n) (hc : 0 < c) (hd : c ≤ d) (hC : d ≤ C)
    (hu : d/n ≤ 1/2) {g : ℕ → ℝ} (hg : ∀ j, |g j| ≤ 1) :
    |optimumMean n (d/n) g - mixedMean n (d/n) g| ≤ steinRate n c C := by
  rw [optimum_gap]
  exact regional_stein _ hn hc hd hC hu (residual_invariant _) (fun _ _ => hg _)

theorem shifted_atom_bound (hm : 0 < μ) (r k j : ℕ) :
    |solution μ (fun i => hit k (r+i)) j| ≤ 1/μ := by
  by_cases hr : r ≤ k
  · have h : (fun i => hit k (r+i)) = hit (k-r) := by
      funext i
      simp only [hit,show r+i = k ↔ i = k-r by omega]
    rw [h]
    exact atom_solution hm _ _
  · have h : (fun i => hit k (r+i)) = (fun _ => 0) := by
      funext i
      rw [hit,if_neg (by omega)]
    rw [h]
    have hz : Stein.mean μ (fun _ => 0) = 0 := by simp [Stein.mean]
    have hs : Stein.centered μ (fun _ => 0) = (fun _ => 0) := by funext i; simp [Stein.centered,hz]
    have hh : solution μ (fun _ => 0) j = 0 := by cases j <;> simp [solution,hs]
    rw [hh,abs_zero]
    positivity

theorem optimum_atom (n : ℕ) (p : ℝ) (k : ℕ) :
    optimumMean n p (hit k) =
      ∑ s ∈ (univ : Finset (Point n)).powerset.filter (fun s => M s = k), bernWeight univ p s := by
  simp only [optimumMean,avg,hit,mul_ite,mul_one,mul_zero,sum_filter]

theorem mixed_atom (n : ℕ) (p : ℝ) (k : ℕ) :
    mixedMean n p (hit k) = avg p (univ : Finset (Point n)) (fun s =>
      if residual s ≤ k then poissonMass (regionMean (univ : Finset (Point n)) p)
        (k-residual s) else 0) := by
  refine avg_congr p fun s _ => ?_
  by_cases hr : residual s ≤ k
  · rw [if_pos hr,← hit_mean]
    congr 1
    funext i
    simp only [hit,show residual s+i = k ↔ i = k-residual s by omega]
  · rw [if_neg hr]
    have he (j : ℕ) : hit k (residual s+j) = 0 := if_neg (by omega)
    simp [Stein.mean,he]

theorem local_smoothing (hn : 0 < n) (hc : 0 < c) (hd : c ≤ d) (hC : d ≤ C)
    (hu : d/n ≤ 1/2) (k : ℕ) :
    √(gridExpectation n d) *
      |optimumMean n (d/n) (hit k) - mixedMean n (d/n) (hit k)| ≤ steinRate n c C / 6 := by
  have hp := hc.trans_le hd
  have ht : 0 < d/n := by positivity
  have ht' : d/n ≤ 1 := by linarith
  let V := (univ : Finset (Point n))
  have hm : 0 < regionMean V (d/n) :=
    region_positive ⟨(⟨0,hn⟩,⟨0,hn⟩),mem_univ _⟩ ht hu
  have hb := gap_bound (triples n) V ht.le ht' hm (number_mean V _) (residual_invariant V)
    (h := fun r i => hit k (r+i)) (show 0 ≤ 1/regionMean V (d/n) by positivity)
    (fun r => shifted_atom_bound hm r k)
  have h₁ := hb.trans (mul_le_mul_of_nonneg_left
    (add_le_add (Real.sqrt_le_sqrt (potential_uniform V hn hc hd hC hu)) le_rfl)
      (by positivity : 0 ≤ 1/regionMean V (d/n)))
  rw [optimum_gap,gridExpectation]
  refine (mul_le_mul_of_nonneg_left h₁ (Real.sqrt_nonneg _)).trans ?_
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 6)]
  refine le_trans ?_ (rate_conversion hn hp hC hm (region_ceiling V ht.le ht'))
  generalize regionMean V (d/n) = u at *
  apply le_of_eq
  rw [← mul_assoc,mul_comm _ (6:ℝ),← mul_assoc]
  congr 1
  field_simp
  rw [mul_assoc,Real.mul_self_sqrt hm.le]

theorem uniform_optimum (hc : 0 < c) (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ d ∈ Set.Icc c C,
      (∀ g : ℕ → ℝ, (∀ j, |g j| ≤ 1) →
        |optimumMean n (d/n) g - mixedMean n (d/n) g| < ε) ∧
      ∀ k, √(gridExpectation n d) *
        |optimumMean n (d/n) (hit k) - mixedMean n (d/n) (hit k)| < ε := by
  have ht : Tendsto (fun n : ℕ => C/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,ht.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num),
    (stein_rate_zero hc C).eventually_lt_const he] with n hn hu hr d hd
  have hb := (div_le_div_of_nonneg_right hd.2 (Nat.cast_nonneg n)).trans hu.le
  exact ⟨fun _ hg => (optimum_smoothing hn hc hd.1 hd.2 hb hg).trans_lt hr,
    fun k => (local_smoothing hn hc hd.1 hd.2 hb k).trans_lt (by linarith)⟩

end
end Conditioning.Square
