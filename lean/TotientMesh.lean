import TotientConstant
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Totient-weighted limits for bounded triangular arrays with moving jumps. -/
namespace Conditioning.Square
open Finset Real Filter Topology MeasureTheory
noncomputable section

abbrev unitMeasure := volume.restrict (Set.Ioc (0:ℝ) 1)

def cell (w : ℝ) (j : ℕ) := Set.Ioc (↑(j-1:ℕ)*w) (j*w)

def mesh (n k : ℕ) (f : ℕ → ℝ) (s : ℝ) :=
  ∑ j ∈ Icc 1 (n/k), (cell ((k:ℝ)/n) j).indicator (fun _ => f (k*j)) s

theorem mesh_integrable (n k : ℕ) (f : ℕ → ℝ) :
    Integrable (mesh n k f) unitMeasure := by
  apply integrable_finset_sum
  intro j _
  exact (integrable_const _).indicator measurableSet_Ioc

theorem mesh_integral {n : ℕ} (hn : 0 < n) (k : ℕ) (f : ℕ → ℝ) :
    (∫ s, mesh n k f s ∂unitMeasure) =
      (k:ℝ)/n * ∑ j ∈ Icc 1 (n/k), f (k*j) := by
  unfold mesh unitMeasure
  rw [integral_finset_sum (f := fun j => (cell ((k:ℝ)/n) j).indicator (fun _ => f (k*j)))
    _ (fun _ _ => (integrable_const _).indicator measurableSet_Ioc),mul_sum]
  apply sum_congr rfl
  intro j hj
  obtain ⟨hl,hu⟩ := mem_Icc.mp hj
  have sub : cell ((k:ℝ)/n) j ⊆ Set.Ioc 0 1 := by
    intro s hs
    refine ⟨lt_of_le_of_lt (by positivity) hs.1,hs.2.trans ?_⟩
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast (Nat.mul_le_mul_right k hu).trans (Nat.div_mul_le_self n k)
  rw [setIntegral_indicator (t := cell ((k:ℝ)/n) j) measurableSet_Ioc,
    Set.inter_eq_right.mpr sub,setIntegral_const,
    cell,Real.volume_real_Ioc,smul_eq_mul,Nat.cast_sub hl,Nat.cast_one,
    show (j:ℝ)*(k/n:ℝ) - (j-1:ℝ)*(k/n:ℝ) = (k/n:ℝ) by ring,
    max_eq_left (by positivity)]

theorem cell_iff {w s : ℝ} {j : ℕ} (hw : 0 < w) (hj : 1 ≤ j) :
    s ∈ cell w j ↔ ⌈s/w⌉₊ = j := by
  rw [Nat.ceil_eq_iff (by omega : j ≠ 0),lt_div_iff₀ hw,div_le_iff₀ hw]
  rfl

theorem mesh_eval {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (f : ℕ → ℝ) (s : ℝ) :
    mesh n k f s = if ⌈s/((k:ℝ)/n)⌉₊ ∈ Icc 1 (n/k) then
      f (k*⌈s/((k:ℝ)/n)⌉₊) else 0 := by
  have hw : 0 < (k:ℝ)/n := by positivity
  unfold mesh
  trans ∑ j ∈ Icc 1 (n/k), if ⌈s/((k:ℝ)/n)⌉₊ = j then f (k*j) else 0
  · apply sum_congr rfl
    intro j hj
    by_cases h : s ∈ cell ((k:ℝ)/n) j
    · rw [Set.indicator_of_mem h,if_pos ((cell_iff hw (mem_Icc.mp hj).1).mp h)]
    · rw [Set.indicator_of_not_mem h,if_neg (mt (cell_iff hw (mem_Icc.mp hj).1).mpr h)]
  · rw [sum_ite_eq]

variable {N : ℕ → ℕ} {F : ℕ → ℕ → ℝ} {B : ℝ}

theorem mesh_bound {n k : ℕ} {f : ℕ → ℝ} (hn : 0 < n) (hk : 0 < k)
    (hB : 0 ≤ B) (hf : ∀ d ∈ Icc 1 n, |f d| ≤ B) (s : ℝ) :
    ‖mesh n k f s‖ ≤ B := by
  rw [mesh_eval hn hk,Real.norm_eq_abs]
  split
  · rename_i h
    obtain ⟨hl,hu⟩ := mem_Icc.mp h
    exact hf _ (mem_Icc.mpr ⟨Nat.mul_pos hk hl,
      (Nat.mul_le_mul_left k hu).trans (Nat.mul_div_le n k)⟩)
  · simpa using hB

def sampleIndex (n k : ℕ) (s : ℝ) := k*⌈s/((k:ℝ)/n)⌉₊

theorem index_limit (hN : ∀ i, 0 < N i) (ht : Tendsto N atTop atTop)
    {k : ℕ} (hk : 0 < k) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun i => (sampleIndex (N i) k s:ℝ)/N i) atTop (𝓝 s) := by
  have hz : Tendsto (fun i => (k:ℝ)/N i) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp ht)
  have hu : Tendsto (fun i => s+(k:ℝ)/N i) atTop (𝓝 s) := by
    simpa using hz.const_add s
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards with i
    have hn := hN i
    have hw : 0 < (k:ℝ)/N i := by positivity
    rw [sampleIndex,Nat.cast_mul,mul_comm,mul_div_assoc]
    exact (div_le_iff₀ hw).mp (Nat.le_ceil _)
  · filter_upwards with i
    have hn := hN i
    have hw : 0 < (k:ℝ)/N i := by positivity
    rw [sampleIndex,Nat.cast_mul,mul_comm,mul_div_assoc]
    have h := mul_le_mul_of_nonneg_right
      (Nat.ceil_lt_add_one (show 0 ≤ s/((k:ℝ)/N i) by positivity)).le hw.le
    rwa [add_mul,div_mul_cancel₀ _ hw.ne',one_mul] at h

theorem mesh_limit (hN : ∀ i, 0 < N i) (ht : Tendsto N atTop atTop)
    {k : ℕ} (hk : 0 < k) {s a : ℝ} (hs : s ∈ Set.Ioo 0 1)
    (hl : ∀ d : ℕ → ℕ, Tendsto (fun i => (d i:ℝ)/N i) atTop (𝓝 s) →
      Tendsto (fun i => F i (d i)) atTop (𝓝 a)) :
    Tendsto (fun i => mesh (N i) k (F i) s) atTop (𝓝 a) := by
  have h := index_limit hN ht hk hs.1
  apply (hl _ h).congr'
  filter_upwards [h.eventually (gt_mem_nhds hs.2)] with i hi
  have hn := hN i
  have hu : sampleIndex (N i) k s ≤ N i := by
    rw [div_lt_iff₀ (by positivity : (0:ℝ) < N i),one_mul] at hi
    exact_mod_cast hi.le
  have hp := hs.1
  have hj : ⌈s/((k:ℝ)/N i)⌉₊ ∈ Icc 1 (N i/k) := mem_Icc.mpr
    ⟨Nat.ceil_pos.mpr (by positivity),(Nat.le_div_iff_mul_le hk).mpr (by rw [mul_comm]; exact hu)⟩
  rw [mesh_eval hn hk,if_pos hj]
  rfl

theorem avoid_point (a : ℝ) : ∀ᵐ s ∂unitMeasure, s ≠ a := by
  apply ae_restrict_of_ae
  rw [ae_iff]
  simp

theorem unit_open : ∀ᵐ s ∂unitMeasure, s ∈ Set.Ioo (0:ℝ) 1 := by
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := 1)),
    avoid_point 1] with s hs h
  exact ⟨hs.1,lt_of_le_of_ne hs.2 h⟩

def weighted (n : ℕ) (f : ℕ → ℝ) :=
  ∑ d ∈ Icc 1 n, (d.totient:ℝ)/d * f d / n

theorem weighted_mesh {n : ℕ} (hn : 0 < n) (f : ℕ → ℝ) :
    weighted n f = ∑' k : ℕ, muWeight k * ∫ s, mesh n k f s ∂unitMeasure := by
  have h (k : ℕ) : (∫ s, mesh n k f s ∂unitMeasure) =
      (k:ℝ)/n * ∑ j ∈ Icc 1 (n/k), f (k*j) := mesh_integral hn k f
  rw [tsum_eq_sum (s := Icc 1 n) (fun k hk => by
    rw [h]
    rw [mem_Icc] at hk
    rcases eq_or_ne k 0 with rfl|hp
    · simp
    · rw [Nat.div_eq_of_lt (show n < k by omega)]
      simp)]
  simp_rw [h,← mul_assoc,mul_sum]
  rw [divisor_reindex n (fun d j => muWeight d * ((d:ℝ)/n) * f (d*j))]
  apply sum_congr rfl
  intro i hi
  have hp := (mem_Icc.mp hi).1
  have hm := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun j => (j.totient:ℝ)) (g := fun j => (j:ℝ))).mp
    (fun j _ => by rw [← Nat.cast_sum,Nat.sum_totient]) i hp
  rw [← hm,sum_div,sum_mul,sum_div]
  apply sum_congr rfl
  rintro ⟨d,j⟩ hj
  have he : d*j = i := (Nat.mem_divisorsAntidiagonal.mp hj).1
  have hd : d ≠ 0 := by rintro rfl; simp at he; omega
  have hj' : j ≠ 0 := by rintro rfl; simp at he; omega
  simp only [← he,muWeight,Nat.cast_mul]
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd
  have hj'' : (j:ℝ) ≠ 0 := by exact_mod_cast hj'
  field_simp
  ring

theorem weighted_limit (hN : ∀ i, 0 < N i) (ht : Tendsto N atTop atTop)
    (hB : 0 ≤ B) (hf : ∀ i, ∀ d ∈ Icc 1 (N i), |F i d| ≤ B) {g : ℝ → ℝ}
    (hl : ∀ᵐ s ∂unitMeasure, ∀ d : ℕ → ℕ, Tendsto (fun i => (d i:ℝ)/N i) atTop (𝓝 s) →
      Tendsto (fun i => F i (d i)) atTop (𝓝 (g s))) :
    Tendsto (fun i => weighted (N i) (F i)) atTop (𝓝 ((6/π^2) * ∫ s, g s ∂unitMeasure)) := by
  rw [← mu_total,← mu_summable.tsum_mul_right]
  simp_rw [weighted_mesh (hN _) _]
  refine tendsto_tsum_of_dominated_convergence
    (g := fun k => muWeight k * ∫ s, g s ∂unitMeasure)
    (hasSum_zeta_two.summable.mul_right B) ?_ ?_
  · intro k
    rcases eq_or_ne k 0 with rfl|hk
    · simp [muWeight]
    have hp := Nat.pos_of_ne_zero hk
    apply Tendsto.const_mul
    refine tendsto_integral_of_dominated_convergence (fun _ => B)
      (fun i => (mesh_integrable _ _ _).aestronglyMeasurable) (integrable_const _) ?_ ?_
    · exact fun i => Eventually.of_forall (mesh_bound (hN i) hp hB (hf i))
    · filter_upwards [hl,unit_open] with s hs ho
      exact mesh_limit hN ht hp ho hs
  · filter_upwards with i k
    rw [Real.norm_eq_abs,abs_mul]
    rcases eq_or_ne k 0 with rfl|hk
    · simp [muWeight]
    refine mul_le_mul (mu_bound k) ?_ (abs_nonneg _) (by positivity)
    have h := norm_integral_le_of_norm_le_const (μ := unitMeasure)
      (Eventually.of_forall (mesh_bound (hN i) (Nat.pos_of_ne_zero hk) hB (hf i)))
    simpa [unitMeasure,Real.volume_real_Ioc,Real.norm_eq_abs] using h

end
end Conditioning.Square
