import EdgeProbability

/-! Regularity of the boundary profile and positivity of its integral. -/
namespace Conditioning.Square
open Finset Real Filter Topology MeasureTheory
noncomputable section

variable {s t y c C : ℝ}

theorem capacity_product (hs : s ∈ Set.Icc (0:ℝ) 1) (d : ℤ) :
    capacity s d * (d.natAbs:ℝ) ≤ 1 := by
  by_cases h : d = 0
  · simp [h]
  have hp : (d.natAbs:ℝ) ≠ 0 := by exact_mod_cast (Int.natAbs_pos.mpr h).ne'
  unfold capacity
  split_ifs
  · rw [div_mul_cancel₀ _ hp]; linarith [hs.1]
  · rw [div_mul_cancel₀ _ hp]; exact hs.2
  · omega

theorem chord_bounds (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) (v : Ray) :
    0 ≤ chord s t v ∧ chord s t v ≤ 2/(rayHeight v:ℝ) := by
  have h (a b : ℤ) : spanTo s t a b * (↑(max a.natAbs b.natAbs):ℝ) ≤ 1 := by
    rcases le_total b.natAbs a.natAbs with h|h
    · rw [max_eq_left h]
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
        (capacity_product hs a)
    · rw [max_eq_right h]
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans
        (capacity_product ht b)
  have hp := height_positive v
  have hn (a b : ℤ) : 0 ≤ spanTo s t a b := le_min (capacity_pos hs a) (capacity_pos ht b)
  refine ⟨add_nonneg (hn _ _) (hn _ _),?_⟩
  rw [le_div_iff₀ (by positivity : (0:ℝ) < rayHeight v),chord,add_mul,rayHeight]
  have he := h (-v.val.1) (-v.val.2)
  rw [Int.natAbs_neg,Int.natAbs_neg] at he
  linarith [h v.val.1 v.val.2]

theorem chord_majorant (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hc : 0 ≤ c) (hC : c ≤ C) (v : Ray) :
    ‖remLog (c*chord s t v)‖ ≤ ((2/3)*(2*C)^3)*(1/(rayHeight v:ℝ)^3) := by
  obtain ⟨hl,hu⟩ := chord_bounds hs ht v
  have h := rem_bounds (a := 0) (b := c*chord s t v) (by norm_num) (mul_nonneg hc hl)
  rw [show remLog 0 = 0 by norm_num [remLog],sub_zero,zero_pow (by decide : 3 ≠ 0),sub_zero] at h
  rw [Real.norm_eq_abs,abs_of_nonneg h.1]
  have hm := mul_le_mul hC hu hl (hc.trans hC)
  refine h.2.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg hc hl) hm 3) (by positivity : (0:ℝ) ≤ 2/3)).trans_eq ?_)
  rw [mul_pow,div_pow]
  ring

theorem chord_summable (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hc : 0 ≤ c) : Summable (fun v : Ray => ‖remLog (c*chord s t v)‖) := by
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (chord_majorant hs ht hc le_rfl)
    (height_summable.mul_left _)

theorem capacity_continuous (d : ℤ) : Continuous (fun s => capacity s d) := by
  unfold capacity
  split_ifs <;> fun_prop

theorem edge_chord_continuous (v : Ray) : Continuous (fun y => chord 0 y v) := by
  unfold chord spanTo
  exact (continuous_const.min (capacity_continuous _)).add
    (continuous_const.min (capacity_continuous _))

theorem edge_series_seq {a b : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 c))
    (hb : Tendsto b atTop (𝓝 y)) (hc : 0 ≤ c) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (ha' : ∀ i, 0 ≤ a i) (hb' : ∀ i, b i ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun i => raySeries (a i) 0 (b i)) atTop (𝓝 (raySeries c 0 y)) := by
  have hz : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  unfold raySeries
  refine tendsto_tsum_of_dominated_convergence
    (height_summable.mul_left ((2/3)*(2*(c+1))^3)) ?_ ?_
  · intro v
    have h : Tendsto (fun i => a i * chord 0 (b i) v) atTop (𝓝 (c * chord 0 y v)) :=
      ha.mul ((edge_chord_continuous v).continuousAt.tendsto.comp hb)
    have hp := mul_nonneg hc (chord_bounds hz hy v).1
    exact (rem_deriv (show -(1/2:ℝ) ≤ c*chord 0 y v by linarith)).continuousAt.tendsto.comp h
  · filter_upwards [ha.eventually_lt_const (by linarith : c < c+1)] with i hi
    exact chord_majorant hz (hb' i) (ha' i) hi.le

theorem edgeH_seq {a b : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 c)) (hb : Tendsto b atTop (𝓝 y))
    (hc : 0 ≤ c) (hy : y ∈ Set.Icc (0:ℝ) 1) (ha' : ∀ i, 0 ≤ a i)
    (hb' : ∀ i, b i ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun i => edgeH (a i) (b i)) atTop (𝓝 (edgeH c y)) := by
  have hz : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have hd := profile_seq (tendsto_const_nhds (x := (0:ℝ))) hb hz hy (fun _ => hz) hb'
  simp only [profile_edge] at hd
  exact Real.continuous_exp.continuousAt.tendsto.comp
    ((((ha.pow 2).neg).mul (hd.add (hb.mul (hb.const_sub 1)))).add
      (edge_series_seq ha hb hc hy ha' hb'))

def clampedH (c y : ℝ) := edgeH (max c 0) (min (max y 0) 1)

theorem clamped_eq (hc : 0 ≤ c) (hy : y ∈ Set.Icc (0:ℝ) 1) : clampedH c y = edgeH c y := by
  rw [clampedH,max_eq_left hc,max_eq_left hy.1,min_eq_left hy.2]

theorem clamped_continuous : Continuous (Function.uncurry clampedH) := by
  apply continuous_iff_seqContinuous.mpr
  intro a x ha
  rw [nhds_prod_eq] at ha
  have hz := tendsto_const_nhds (x := (0:ℝ)) (f := (atTop : Filter ℕ))
  have hm (z : ℝ) : min (max z 0) 1 ∈ Set.Icc (0:ℝ) 1 :=
    ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
  exact edgeH_seq (ha.fst.max hz) ((ha.snd.max hz).min tendsto_const_nhds)
    (le_max_right _ _) (hm _) (fun _ => le_max_right _ _) (fun _ => hm _)

theorem edgeH_continuous (hc : 0 ≤ c) : ContinuousOn (edgeH c) (Set.Icc 0 1) := by
  have hp : Continuous (fun y : ℝ => (c,y)) := continuous_const.prodMk continuous_id
  have h := clamped_continuous.comp hp
  change Continuous (clampedH c) at h
  exact h.continuousOn.congr (fun _ hy => (clamped_eq hc hy).symm)

def edgeK (c : ℝ) := 4/((6/π^2)*c) * ∫ y in (0:ℝ)..1, edgeH c y

theorem edgeK_pos (hc : 0 < c) : 0 < edgeK c := by
  unfold edgeK
  apply mul_pos (by have := Real.pi_pos; positivity)
  exact intervalIntegral.integral_pos zero_lt_one (edgeH_continuous hc.le)
    (fun _ _ => (edgeH_pos _ _).le) ⟨0,⟨le_rfl,zero_le_one⟩,edgeH_pos _ _⟩

theorem edgeK_continuous : ContinuousOn edgeK (Set.Ioi 0) := by
  have hi : Continuous (fun c => ∫ y in (0:ℝ)..1, clampedH c y) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := clampedH) clamped_continuous continuous_const
  have hg : ContinuousOn (fun c : ℝ => (4:ℝ)/((6/π^2)*c)) (Set.Ioi 0) :=
    continuousOn_const.div (continuousOn_const.mul continuousOn_id)
      (fun c hc => by have h : 0 < c := hc; have := Real.pi_pos; positivity)
  refine (hg.mul hi.continuousOn).congr ?_
  intro c hc
  unfold edgeK
  apply congrArg (fun z : ℝ => 4/((6/π^2)*c) * z)
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le zero_le_one]
  exact fun _ hy => (clamped_eq (le_of_lt hc) hy).symm

end
end Conditioning.Square
