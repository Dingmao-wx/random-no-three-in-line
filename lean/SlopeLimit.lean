import SlopeSum

namespace Conditioning.Square
open Finset Real Filter Topology RandomGrid
noncomputable section

def widthScale (n : ℕ) := log (n:ℝ) * log (log (n:ℝ))
def depthScale (n a : ℕ) := (a:ℝ)*widthScale n/n

variable {N a b A B : ℕ → ℕ} {t y z : ℝ}

theorem width_growth (hN : Tendsto N atTop atTop) :
    Tendsto (fun i => widthScale (N i)) atTop atTop := by
  have h : Tendsto (fun i => log (N i:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
  exact h.atTop_mul_atTop₀ (tendsto_log_atTop.comp h)

theorem log_small {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun i => log (f i)/f i) atTop (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hf

theorem depth_small (hN : Tendsto N atTop atTop)
    (ha : Tendsto (fun i => depthScale (N i) (a i)) atTop (𝓝 t)) :
    Tendsto (fun i => (a i:ℝ)/N i) atTop (𝓝 0) ∧
    Tendsto (fun i => (a i:ℝ)/N i * (1+log (N i:ℝ))) atTop (𝓝 0) := by
  have hw := width_growth hN
  have h : Tendsto (fun i => log (N i:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
  have h₀ : Tendsto (fun i => (a i:ℝ)/N i) atTop (𝓝 0) := by
    apply (ha.div_atTop hw).congr'
    filter_upwards [hw.eventually_gt_atTop 0] with i hi
    unfold depthScale
    rw [div_right_comm,mul_div_cancel_right₀ _ hi.ne']
  refine ⟨h₀,?_⟩
  have hh := tendsto_log_atTop.comp h
  have h₁ := h₀.add (ha.div_atTop hh)
  rw [zero_add] at h₁
  apply h₁.congr'
  filter_upwards [hh.eventually_gt_atTop 0] with i hi
  change 0 < log (log (N i:ℝ)) at hi
  simp only [Function.comp_apply,depthScale,widthScale]
  rw [div_right_comm ((a i:ℝ)*_),← mul_assoc,mul_div_cancel_right₀ _ hi.ne']
  ring

theorem log_depth (hN : Tendsto N atTop atTop) (ht : 0 < t)
    (ha : Tendsto (fun i => depthScale (N i) (a i)) atTop (𝓝 t)) :
    Tendsto (fun i => log (a i:ℝ)/log (N i:ℝ)) atTop (𝓝 1) := by
  have h : Tendsto (fun i => log (N i:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
  have hh : Tendsto (fun i => log (log (N i:ℝ))) atTop atTop := tendsto_log_atTop.comp h
  have h₀ := log_small h
  have h₁ := (log_small hh).mul h₀
  have he := ((((ha.log ht.ne').div_atTop h).add_const 1).sub h₀).sub h₁
  norm_num at he
  apply he.congr'
  filter_upwards [ha.eventually_const_lt ht,h.eventually_gt_atTop 0,
    hh.eventually_gt_atTop 0,hN.eventually_gt_atTop 0] with i hi hl hll hn
  have hp : a i ≠ 0 := by rintro hz; simp [depthScale,hz] at hi
  rw [depthScale,widthScale,log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul hl.ne' hll.ne']
  field_simp
  ring

theorem ratio_width (hN : Tendsto N atTop atTop) (ht : 0 < t)
    (ha : Tendsto (fun i => depthScale (N i) (a i)) atTop (𝓝 t))
    (hb : Tendsto (fun i => (b i:ℝ)/N i) atTop (𝓝 y)) :
    Tendsto (fun i => (↑(b i / a i:ℕ):ℝ)/widthScale (N i)) atTop (𝓝 (y/t)) := by
  have hw := width_growth hN
  have h : Tendsto (fun i => ((b i:ℝ)/a i)/widthScale (N i)) atTop (𝓝 (y/t)) := by
    apply (hb.div ha ht.ne').congr'
    filter_upwards [hN.eventually_gt_atTop 0] with i hn
    simp only [Pi.div_apply,depthScale]
    rw [div_div_div_cancel_right₀ (by positivity : (N i:ℝ) ≠ 0)]
    ring
  have hl := h.sub ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hw)
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl h ?_ ?_
  · filter_upwards [ha.eventually_const_lt ht,hw.eventually_gt_atTop 0] with i hi hw'
    have hp : 0 < a i := Nat.pos_of_ne_zero (by intro hz; simp [depthScale,hz] at hi)
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr (div_close _ hp)) hw'.le
  · filter_upwards [hw.eventually_gt_atTop 0] with i hi
    exact div_le_div_of_nonneg_right Nat.cast_div_le hi.le

theorem log_ratio_width (hN : Tendsto N atTop atTop) (ht : 0 < t) (hy : 0 < y)
    (ha : Tendsto (fun i => depthScale (N i) (a i)) atTop (𝓝 t))
    (hb : Tendsto (fun i => (b i:ℝ)/N i) atTop (𝓝 y)) :
    Tendsto (fun i => log (↑(b i/a i:ℕ):ℝ)/log (log (N i:ℝ))) atTop (𝓝 1) := by
  have h : Tendsto (fun i => log (N i:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
  have hh : Tendsto (fun i => log (log (N i:ℝ))) atTop atTop := tendsto_log_atTop.comp h
  have hq := ratio_width hN ht ha hb
  have hp := div_pos hy ht
  have he := (((hq.log hp.ne').div_atTop hh).add_const 1).add (log_small hh)
  norm_num at he
  apply he.congr'
  filter_upwards [hq.eventually_const_lt hp,h.eventually_gt_atTop 0,
    hh.eventually_gt_atTop 0] with i hi hl hll
  have hne : (↑(b i/a i:ℕ):ℝ) ≠ 0 := by intro hz; rw [hz,zero_div] at hi; exact lt_irrefl _ hi
  rw [widthScale,log_div hne (by positivity),log_mul hl.ne' hll.ne']
  field_simp
  ring

theorem slopes_limit (hN : Tendsto N atTop atTop) (ht : 0 < t) (hy : 0 < y)
    (ha : Tendsto (fun i => depthScale (N i) (a i)) atTop (𝓝 t))
    (hb : Tendsto (fun i => (b i:ℝ)/N i) atTop (𝓝 y))
    (hB : Tendsto (fun i => (B i:ℝ)/N i) atTop (𝓝 z))
    (hboard : ∀ᶠ i in atTop, b i ≤ N i ∧ B i ≤ A i ∧ A i ≤ N i) :
    Tendsto (fun i => slopes (a i) (b i) (A i) (B i) (N i)/(N i:ℝ)^2)
      atTop (𝓝 ((6/π^2)*t*z)) := by
  have hw := width_growth hN
  have he := (((ha.mul hB).mul (log_depth hN ht ha)).mul
    (log_ratio_width hN ht hy ha hb)).const_mul (6/π^2)
  have hm : Tendsto (fun i => (a i:ℝ)*B i*((6/π^2)*log (a i:ℝ))*
      log (↑(b i/a i:ℕ):ℝ)/(N i:ℝ)^2) atTop (𝓝 ((6/π^2)*t*z)) := by
    rw [mul_one,mul_one,← mul_assoc] at he
    apply he.congr'
    filter_upwards [hw.eventually_gt_atTop 0,hN.eventually_gt_atTop 0] with i hi hn
    have h := ne_of_gt hi
    unfold widthScale at h
    have h₁ := left_ne_zero_of_mul h
    have h₂ := right_ne_zero_of_mul h
    unfold depthScale widthScale
    field_simp
    ring
  obtain ⟨hs,hz⟩ := depth_small hN ha
  have hu := hz.const_mul 11
  rw [mul_zero] at hu
  have hl := hm.sub hu
  have hr := hm.add hu
  rw [sub_zero] at hl
  rw [add_zero] at hr
  have hbd : ∀ᶠ i in atTop,
      |slopes (a i) (b i) (A i) (B i) (N i)/(N i:ℝ)^2 -
       (a i:ℝ)*B i*((6/π^2)*log (a i:ℝ))*log (↑(b i/a i:ℕ):ℝ)/(N i:ℝ)^2| ≤
       11*((a i:ℝ)/N i*(1+log (N i:ℝ))) := by
    filter_upwards [hs.eventually_lt hb hy,hboard,hN.eventually_gt_atTop 0,
      ha.eventually_const_lt ht] with i hi hd hn hw'
    have hp : 0 < a i := Nat.pos_of_ne_zero (by intro hz'; simp [depthScale,hz'] at hw')
    have hab : a i ≤ b i := by
      have h := (div_lt_div_iff_of_pos_right (by positivity : (0:ℝ) < N i)).mp hi
      exact_mod_cast h.le
    rw [← sub_div,abs_div,abs_of_nonneg (sq_nonneg (N i:ℝ))]
    refine (div_le_div_of_nonneg_right (slope_error hp hab hd.1 hd.2.1 hd.2.2)
      (sq_nonneg (N i:ℝ))).trans_eq ?_
    field_simp
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hr ?_ ?_
  · filter_upwards [hbd] with i hi
    linarith [(abs_le.mp hi).1]
  · filter_upwards [hbd] with i hi
    linarith [(abs_le.mp hi).2]

def otherSide {n : ℕ} (j : Fin n) := n-1-j.val

def oppositeModel {n : ℕ} (x : Point n) :=
  (x.2.val:ℝ)*otherSide x.2 + (x.1.val:ℝ)*otherSide x.1 +
  (slopes x.1.val x.2.val (otherSide x.1) (otherSide x.2) n +
   slopes x.1.val (otherSide x.2) (otherSide x.1) x.2.val n)

theorem other_limit (hN : Tendsto N atTop atTop) (j : ∀ i, Fin (N i))
    (hj : Tendsto (fun i => unitCoord (j i)) atTop (𝓝 y)) :
    Tendsto (fun i => (otherSide (j i):ℝ)/N i) atTop (𝓝 (1-y)) := by
  have hz : Tendsto (fun i => 1/(N i:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hN)
  have h := ((tendsto_const_nhds (x := (1:ℝ))).sub hz).sub hj
  rw [sub_zero] at h
  apply h.congr
  intro i
  have hn := Nat.zero_lt_of_lt (j i).isLt
  have hle : (j i).val ≤ N i-1 := by have := (j i).isLt; omega
  rw [unitCoord,otherSide,Nat.cast_sub hle,Nat.cast_sub hn,Nat.cast_one,sub_div,sub_div,
    div_self (by positivity : (N i:ℝ) ≠ 0)]

theorem model_limit (hN : Tendsto N atTop atTop) (x : ∀ i, Point (N i))
    (ht : 0 < t) (hy : y ∈ Set.Ioo (0:ℝ) 1)
    (ha : Tendsto (fun i => depthScale (N i) (x i).1.val) atTop (𝓝 t))
    (hb : Tendsto (fun i => unitCoord (x i).2) atTop (𝓝 y)) :
    Tendsto (fun i => oppositeModel (x i)/(N i:ℝ)^2)
      atTop (𝓝 (y*(1-y)+(6/π^2)*t)) := by
  have h₀ := (depth_small hN ha).1
  have hA := other_limit hN (fun i => (x i).1) h₀
  have hB := other_limit hN (fun i => (x i).2) hb
  rw [sub_zero] at hA
  have h₁ := hB.eventually_lt hA (by linarith [hy.1])
  have h₂ := hb.eventually_lt hA hy.2
  have hp := slopes_limit (a := fun i => (x i).1.val) (A := fun i => otherSide (x i).1)
    (b := fun i => (x i).2.val) hN ht hy.1 ha hb hB (by
      filter_upwards [h₁] with i hi
      have hn := Nat.zero_lt_of_lt (x i).1.isLt
      have he := (div_lt_div_iff_of_pos_right (by positivity : (0:ℝ) < N i)).mp hi
      exact ⟨(x i).2.isLt.le,by exact_mod_cast he.le,by unfold otherSide; omega⟩)
  have hm := slopes_limit (a := fun i => (x i).1.val) (A := fun i => otherSide (x i).1)
    (B := fun i => (x i).2.val) hN ht (sub_pos.mpr hy.2) ha hB hb (by
      filter_upwards [h₂] with i hi
      have hn := Nat.zero_lt_of_lt (x i).1.isLt
      have he := (div_lt_div_iff_of_pos_right (by positivity : (0:ℝ) < N i)).mp hi
      exact ⟨by unfold otherSide; omega,by exact_mod_cast he.le,by unfold otherSide; omega⟩)
  have h := ((hb.mul hB).add (h₀.mul hA)).add (hp.add hm)
  rw [zero_mul,add_zero,show 6/π^2*t*(1-y)+6/π^2*t*y = 6/π^2*t by ring] at h
  apply h.congr
  intro i
  unfold oppositeModel unitCoord
  ring

end
end Conditioning.Square
