import EdgeConstant
import StripMesh

/-! The expected number of isolated points in a fixed scaled boundary rectangle. -/
namespace Conditioning.Square
open Finset Real Filter Topology MeasureTheory RandomGrid
noncomputable section

variable {n : ℕ} {N : ℕ → ℕ} {c : ℕ → ℝ} {c₀ T Y : ℝ}

def normalStep (n : ℕ) := widthScale n / n

theorem normal_vanish (ht : Tendsto N atTop atTop) :
    Tendsto (fun i => normalStep (N i)) atTop (𝓝 0) := by
  have hn : Tendsto (fun i => (N i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ht
  have hu : Tendsto (fun i => log (N i:ℝ)^2 / N i) atTop (𝓝 0) := by
    simpa using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp hn
  have hl := tendsto_log_atTop.comp hn
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [(width_growth ht).eventually_gt_atTop 0] with i hi
    unfold normalStep
    positivity
  · filter_upwards [hl.eventually_gt_atTop 0] with i hi
    change 0 < log (N i:ℝ) at hi
    unfold normalStep widthScale
    rw [sq]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.log_le_self hi.le) hi.le) (by positivity)

theorem normal_cover (ht : Tendsto N atTop atTop) (T : ℝ) :
    ∀ᶠ i in atTop, 0 < normalStep (N i) ∧ T ≤ (N i:ℝ)*normalStep (N i) := by
  filter_upwards [ht.eventually_gt_atTop 0,(width_growth ht).eventually_gt_atTop 0,
    (width_growth ht).eventually_ge_atTop T] with i hn hw hT
  unfold normalStep
  rw [mul_div_cancel₀ _ (by positivity : (N i:ℝ) ≠ 0)]
  exact ⟨by positivity,hT⟩

def siteScale (d : ℝ) (x : Point n) :=
  (n:ℝ)^((6/π^2)*d^2) * siteProduct x (d/n)

def scaleBound (C : ℝ) := Real.exp (12*C^3 + 3*C^2)

theorem siteScale_bound (x : Point n) {d C : ℝ} (hd : 0 ≤ d) (hC : d ≤ C)
    (hu : d/n ≤ 1/2) :
    |siteScale d x| ≤ scaleBound C * Real.exp (-(d/n)^2 * crossPairs x) := by
  have hn := Nat.zero_lt_of_lt x.1.isLt
  have hp := product_pos (by positivity : 0 ≤ d/n) hu x
  have he := (abs_le.mp (site_main x hd hu)).2
  unfold siteScale scaleBound
  rw [abs_of_pos (by positivity),Real.rpow_def_of_pos (by positivity : (0:ℝ) < n),
    ← Real.exp_log hp,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  rw [show log (n:ℝ) * (6 / π ^ 2 * d ^ 2) = 6*d^2/π^2 * log (n:ℝ) by ring]
  linarith [pow_le_pow_left₀ hd hC 3,pow_le_pow_left₀ hd hC 2]

theorem siteScale_uniform (ht : Tendsto N atTop atTop) (hc : Tendsto c atTop (𝓝 c₀))
    (hp : 0 < c₀) :
    ∀ᶠ i in atTop, ∀ x : Point (N i), |siteScale (c i) x| ≤ scaleBound (c₀+1) := by
  have hz : Tendsto (fun i => c i/N i) atTop (𝓝 0) :=
    hc.div_atTop (tendsto_natCast_atTop_atTop.comp ht)
  filter_upwards [hc.eventually_const_lt hp,hc.eventually_lt_const (by linarith : c₀ < c₀+1),
    hz.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)] with i hi hj hk x
  refine (siteScale_bound x hi.le hj.le hk.le).trans ?_
  exact mul_le_of_le_one_right (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))

def scaledStrip (n : ℕ) (d T Y : ℝ) :=
  stripSum (normalStep n) T fun a : Fin n =>
    stripSum (1/n) Y fun b : Fin n => siteScale d (a,b)

theorem scaled_strip_limit (hN : ∀ i, 0 < N i) (ht : Tendsto N atTop atTop)
    (hc : Tendsto c atTop (𝓝 c₀)) (hp : 0 < c₀) (T : ℝ) (hY : Y ≤ 1) :
    Tendsto (fun i => scaledStrip (N i) (c i) T Y) atTop
      (𝓝 (∫ t in Set.Ioc 0 T, ∫ y in Set.Ioc 0 Y,
        edgeH c₀ y * Real.exp (-(6/π^2)*c₀^2*t))) := by
  refine rectangle_limit (P := fun i a b => siteScale (c i) (a,b)) hY hN ht
    (normal_cover ht T) (normal_vanish ht) (Real.exp_pos (12*(c₀+1)^3+3*(c₀+1)^2)).le
    ((siteScale_uniform ht hc hp).mono fun _ hi a b => hi (a,b)) ?_
  intro t hT y hy a b ha hb
  apply layer_probability ht (fun i => (a i,b i)) hT.1 ⟨hy.1,hy.2.trans_le hY⟩ _ hb hc hp
  simpa only [depthScale,normalStep,mul_div_assoc] using ha

/-- Exact Bernoulli expectation restricted to a deterministic set of sites. -/
def regionMean (R : Finset (Point n)) (p : ℝ) :=
  ∑ S ∈ (univ : Finset (Point n)).powerset,
    ((R ∩ iso (triples n) S).card:ℝ) * bernWeight univ p S

theorem region_mean (R : Finset (Point n)) (p : ℝ) :
    regionMean R p = ∑ x ∈ R, p * siteProduct x p := by
  unfold regionMean siteProduct
  simp_rw [← site_mass,sum_filter]
  rw [sum_comm (s := R)]
  apply sum_congr rfl
  intro S _
  rw [← sum_filter,show R.filter (fun x => x ∈ iso (triples n) S) = R ∩ iso (triples n) S by
    ext; simp,sum_const,nsmul_eq_mul]

def stripSites (n : ℕ) (T Y : ℝ) :=
  (univ : Finset (Point n)).filter fun x => depthScale n x.1.val < T ∧ unitCoord x.2 < Y

def meanScale (n : ℕ) (d : ℝ) := (n:ℝ)^((1:ℝ)-(6/π^2)*d^2)/widthScale n

theorem strip_exact (hn : 0 < n) (d T Y : ℝ) :
    regionMean (stripSites n T Y) (d/n) / meanScale n d = d * scaledStrip n d T Y := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  rw [region_mean,stripSites,sum_filter,meanScale,Real.rpow_sub hp,Real.rpow_one]
  unfold scaledStrip stripSum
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
    · unfold siteScale
      rw [div_div_eq_mul_div,div_div_eq_mul_div]
      ring
    · simp
  · simp [ha]

def stripConstant (d T Y : ℝ) :=
  (1 / ((6/π^2)*d)) * (∫ y in (0:ℝ)..Y, edgeH d y) *
    (1 - Real.exp (-(6/π^2)*d^2*T))

theorem strip_eval_integral (hp : 0 < c₀) (hT : 0 ≤ T) (hY : 0 ≤ Y) :
    c₀ * (∫ t in Set.Ioc 0 T, ∫ y in Set.Ioc 0 Y,
      edgeH c₀ y * Real.exp (-(6/π^2)*c₀^2*t)) = stripConstant c₀ T Y := by
  simp_rw [integral_mul_const]
  rw [integral_const_mul,← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_comp_mul_left Real.exp
      (show -(6/π^2)*c₀^2 ≠ 0 by
        have := Real.pi_pos
        exact mul_ne_zero (neg_ne_zero.mpr (by positivity)) (by positivity)),
    integral_exp,mul_zero,Real.exp_zero,smul_eq_mul,stripConstant,intervalIntegral.integral_of_le hY]
  have := Real.pi_pos
  field_simp
  ring

/-- Cumulative intensity for any fixed normal and tangential cutoffs. -/
theorem strip_mean_limit (hN : ∀ i, 0 < N i) (ht : Tendsto N atTop atTop)
    (hc : Tendsto c atTop (𝓝 c₀)) (hp : 0 < c₀) (hT : 0 ≤ T) (hY : Y ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun i => regionMean (stripSites (N i) T Y) (c i/N i) / meanScale (N i) (c i))
      atTop (𝓝 (stripConstant c₀ T Y)) := by
  simp_rw [strip_exact (hN _)]
  rw [← strip_eval_integral hp hT hY.1]
  exact hc.mul (scaled_strip_limit hN ht hc hp T hY.2)

theorem strip_full (d T : ℝ) :
    stripConstant d T 1 = edgeK d / 4 * (1 - Real.exp (-(6/π^2)*d^2*T)) := by
  unfold stripConstant edgeK
  ring

theorem strip_exhaust (hp : 0 < c₀) :
    Tendsto (fun T => stripConstant c₀ T 1) atTop (𝓝 (edgeK c₀ / 4)) := by
  have hneg : -(6/π^2)*c₀^2 < 0 := by
    have := Real.pi_pos
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)
  have h := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hneg)
  simpa only [Function.comp_apply,id_eq,sub_zero,mul_one,strip_full] using
    (h.const_sub 1).const_mul (edgeK c₀ / 4)

end
end Conditioning.Square
