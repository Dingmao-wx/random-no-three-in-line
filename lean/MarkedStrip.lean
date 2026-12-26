import SpatialCounts

/-! Integrating varying tests of marked locations over one side. -/
namespace Conditioning.Square
open Finset Real Filter Topology MeasureTheory RandomGrid
noncomputable section
open scoped Classical
variable {n : ℕ} {d : ℕ → ℝ} {v T : ℝ}

abbrev Mark := Fin 4 × ℝ × ℝ

def Moving (f : ℕ → Mark → ℝ) (g : Mark → ℝ) :=
  ∀ (z : ℕ → Mark) (x : Mark), Tendsto z atTop (𝓝 x) →
    Tendsto (fun n => f n (z n)) atTop (𝓝 (g x))

def rawTest (i : Fin 4) (n : ℕ) (p T : ℝ) (f : Mark → ℝ) :=
  ∑ x ∈ rawSide n i T 1, siteProb p x * f (i,normal i x,tangent i x)

def meshTest (i : Fin 4) (n : ℕ) (d T : ℝ) (f : Mark → ℝ) :=
  stripSum (normalStep n) T fun a : Fin n =>
    stripSum (1/n) 1 fun b : Fin n =>
      siteScale d (a,b) * f (i,depthScale n a.val,unitCoord b)

theorem raw_exact (i : Fin 4) (hn : 0 < n) (d T : ℝ) (f : Mark → ℝ) :
    rawTest i n (d/n) T f / meanScale n d = d * meshTest i n d T f := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have he : rawTest i n (d/n) T f =
      ∑ x ∈ stripSites n T 1, siteProb (d/n) x * f (i,depthScale n x.1.val,unitCoord x.2) := by
    rw [rawTest,rawSide,stripSites,sum_filter,sum_filter]
    refine Fintype.sum_equiv (orient n i.val) _ _ ?_
    intro x
    rw [siteProb,siteProb,orient_product]
    rfl
  rw [he,stripSites,sum_filter,meanScale,Real.rpow_sub hp,Real.rpow_one]
  unfold meshTest stripSum
  rw [Fintype.sum_prod_type,sum_div,mul_sum,mul_sum]
  apply sum_congr rfl
  intro a _
  simp only [normalStep,depthScale,unitCoord,mul_one_div,mul_div_assoc]
  by_cases ha : (a.val:ℝ)*(widthScale n / n) < T
  · simp only [ha,true_and,if_true]
    rw [sum_div,mul_sum,mul_sum,mul_sum]
    apply sum_congr rfl
    intro b _
    split
    · unfold siteScale siteProb
      rw [div_div_eq_mul_div,div_div_eq_mul_div]
      ring
    · simp
  · simp [ha]

variable {f : ℕ → Mark → ℝ} {g : Mark → ℝ}

theorem moving_succ (h : Moving f g) (z : ℕ → Mark) (x : Mark) (hz : Tendsto z atTop (𝓝 x)) :
    Tendsto (fun n => f (n+1) (z n)) atTop (𝓝 (g x)) := by
  let u : ℕ → Mark := fun n => z (n-1)
  have hu : Tendsto u atTop (𝓝 x) := (tendsto_add_atTop_iff_nat 1).mp hz
  exact (tendsto_add_atTop_iff_nat 1).mpr (h u x hu)

def sideIntegral (v T : ℝ) (g : Mark → ℝ) (i : Fin 4) :=
  criticalC * (∫ t in Set.Ioc 0 T, ∫ y in Set.Ioc 0 1,
    edgeH criticalC y * Real.exp (-t) * g (i,t,y)) * Real.exp (-v)

theorem raw_limit (hd : ∀ᶠ n in atTop, 0 ≤ d n)
    (hv : Tendsto (fun n => windowCoord n (d n)) atTop (𝓝 v))
    (hf : ∀ᶠ n in atTop, ∀ z, |f n z| ≤ 1) (h : Moving f g) (i : Fin 4) (T : ℝ) :
    Tendsto (fun n => rawTest i n (d n/n) T (f n)) atTop (𝓝 (sideIntegral v T g i)) := by
  have hc := window_parameter hd hv
  have hm : Tendsto (fun n => meshTest i n (d n) T (f n)) atTop
      (𝓝 (∫ t in Set.Ioc 0 T, ∫ y in Set.Ioc 0 1,
        edgeH criticalC y * Real.exp (-t) * g (i,t,y))) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    have ht := tendsto_add_atTop_nat 1
    have ha := hc.comp ht
    refine rectangle_limit (P := fun j a b => siteScale (d (j+1)) (a,b) *
      f (j+1) (i,depthScale (j+1) a.val,unitCoord b)) le_rfl
      (fun j => Nat.succ_pos j) ht (normal_cover ht T) (normal_vanish ht)
      (B := scaleBound (criticalC+1)) (Real.exp_pos _).le ?_ ?_
    · filter_upwards [siteScale_uniform ht ha critical_pos, ht.eventually hf] with j hj hj' a b
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hj' _)).trans (hj (a,b))
    · intro t hT y hy a b hat hb
      have hn : Tendsto (fun j => depthScale (j+1) (a j).val) atTop (𝓝 t) := by
        simpa only [depthScale,normalStep,mul_div_assoc] using hat
      have hp := layer_probability ht (fun j => (a j,b j)) hT.1 hy hn hb ha critical_pos
      rw [neg_mul,critical_identity,neg_one_mul] at hp
      exact hp.mul (moving_succ h _ _ (tendsto_const_nhds.prodMk_nhds (hn.prodMk_nhds hb)))
  refine ((hc.mul hm).mul (critical_scale hv)).congr' ?_
  filter_upwards [eventually_gt_atTop 0,deep_eventually] with n hn hg
  rw [← raw_exact i hn,div_mul_cancel₀ _ (by rw [mean_scale_window hg]; exact (Real.exp_pos _).ne')]

end
end Conditioning.Square
