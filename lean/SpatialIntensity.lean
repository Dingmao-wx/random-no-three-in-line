import SideAssignment

/-! Intensities of nearest-side half-open rectangles in the critical window. -/
namespace Conditioning.Square
open Finset Real Filter Topology RandomGrid Slices
noncomputable section
open scoped Classical
variable {n : ℕ} {d : ℕ → ℝ} {v c : ℝ}
open Arrival RandomGrid.Scan Decouple

variable {T Y : ℝ}

theorem critical_scale (hv : Tendsto (fun n => windowCoord n (d n)) atTop (𝓝 v)) :
    Tendsto (fun n => meanScale n (d n)) atTop (𝓝 (Real.exp (-v))) :=
  (Real.continuous_exp.continuousAt.tendsto.comp hv.neg).congr'
    (deep_eventually.mono fun _ hg => (mean_scale_window hg _).symm)

theorem critical_strip (hd : ∀ᶠ n in atTop, 0 ≤ d n)
    (hv : Tendsto (fun n => windowCoord n (d n)) atTop (𝓝 v))
    (hT : 0 ≤ T) (hY : Y ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun n => regionMean (stripSites n T Y) (d n/n)) atTop
      (𝓝 (stripConstant criticalC T Y * Real.exp (-v))) := by
  have h : Tendsto (fun n => regionMean (stripSites n T Y) (d n/n) / meanScale n (d n))
      atTop (𝓝 (stripConstant criticalC T Y)) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    exact strip_mean_limit (fun i => Nat.succ_pos i) (tendsto_add_atTop_nat 1)
      ((window_parameter hd hv).comp (tendsto_add_atTop_nat 1)) critical_pos hT hY
  apply (h.mul (critical_scale hv)).congr'
  filter_upwards [deep_eventually] with n hg
  rw [div_mul_cancel₀ _ (by rw [mean_scale_window hg]; exact (Real.exp_pos _).ne')]

theorem critical_band (hd : ∀ᶠ n in atTop, 0 ≤ d n)
    (hv : Tendsto (fun n => windowCoord n (d n)) atTop (𝓝 v)) (hT : 0 ≤ T) :
    Tendsto (fun n => regionMean (boundaryBand n T) (d n/n)) atTop
      (𝓝 (4 * (stripConstant criticalC T 1 * Real.exp (-v)))) := by
  have h : Tendsto (fun n => regionMean (boundaryBand n T) (d n/n) / meanScale n (d n))
      atTop (𝓝 (edgeK criticalC * (1 - Real.exp (-(6/π^2)*criticalC^2*T)))) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    exact band_mean_limit (fun i => Nat.succ_pos i) (tendsto_add_atTop_nat 1)
      ((window_parameter hd hv).comp (tendsto_add_atTop_nat 1)) critical_pos hT
  rw [strip_full,show 4 * (edgeK criticalC / 4 * (1-Real.exp (-(6/π^2)*criticalC^2*T)) *
      Real.exp (-v)) = edgeK criticalC * (1-Real.exp (-(6/π^2)*criticalC^2*T))*Real.exp (-v) by ring]
  apply (h.mul (critical_scale hv)).congr'
  filter_upwards [deep_eventually] with n hg
  rw [div_mul_cancel₀ _ (by rw [mean_scale_window hg]; exact (Real.exp_pos _).ne')]

theorem critical_marked (hd : ∀ᶠ n in atTop, 0 ≤ d n)
    (hv : Tendsto (fun n => windowCoord n (d n)) atTop (𝓝 v))
    (i : Fin 4) (hT : 0 ≤ T) (hY : Y ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun n => regionMean (markedSide n i T Y) (d n/n)) atTop
      (𝓝 (stripConstant criticalC T Y * Real.exp (-v))) := by
  have he := ((critical_strip hd hv hT (show (1:ℝ) ∈ Set.Icc 0 1 by simp)).const_mul 4).sub
    (critical_band hd hv hT)
  rw [sub_self] at he
  have hp := window_parameter hd hv
  have hu := hp.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have hh := ((eventually_gt_atTop (0:ℕ)).and (hp.eventually_const_lt critical_pos)).and
    (hu.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num))
  have ha : Tendsto (fun n => regionMean (stripSites n T Y) (d n/n) -
      regionMean (markedSide n i T Y) (d n/n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_ ?_
    · filter_upwards [hh] with n hn
      exact (corner_bound (n := n) i T Y (div_pos hn.1.2 (by exact_mod_cast hn.1.1)) hn.2.le).1
    · filter_upwards [hh] with n hn
      exact (corner_bound (n := n) i T Y (div_pos hn.1.2 (by exact_mod_cast hn.1.1)) hn.2.le).2
  simpa only [sub_sub_cancel,sub_zero] using (critical_strip hd hv hT hY).sub ha

structure EdgeBox where
  side : Fin 4
  t₀ : ℝ
  t₁ : ℝ
  y₀ : ℝ
  y₁ : ℝ
  ht : 0 ≤ t₀
  ht' : t₀ ≤ t₁
  hy : 0 ≤ y₀
  hy' : y₀ ≤ y₁
  hu : y₁ ≤ 1

def slab (n : ℕ) (i : Fin 4) (a b Y : ℝ) :=
  markedSide n i b Y \ markedSide n i a Y

def EdgeBox.sites (B : EdgeBox) (n : ℕ) :=
  slab n B.side B.t₀ B.t₁ B.y₁ \ slab n B.side B.t₀ B.t₁ B.y₀

def EdgeBox.massAt (B : EdgeBox) (v : ℝ) :=
  ((stripConstant criticalC B.t₁ B.y₁ - stripConstant criticalC B.t₀ B.y₁) -
   (stripConstant criticalC B.t₁ B.y₀ - stripConstant criticalC B.t₀ B.y₀)) * Real.exp (-v)

def EdgeBox.carrier (B : EdgeBox) : Set (Fin 4 × ℝ × ℝ) :=
  {z | z.1 = B.side ∧ z.2.1 ∈ Set.Ico B.t₀ B.t₁ ∧ z.2.2 ∈ Set.Ico B.y₀ B.y₁}

def markPoint (x : Point n) := (nearest x, normal (nearest x) x, tangent (nearest x) x)

theorem slab_mem (i : Fin 4) {a b : ℝ} (x : Point n) :
    x ∈ slab n i a b Y ↔ nearest x = i ∧ normal i x ∈ Set.Ico a b ∧ tangent i x < Y := by
  simp only [slab,mem_sdiff,markedSide,rawSide,mem_filter,mem_univ,true_and,Set.mem_Ico]
  constructor
  · rintro ⟨⟨⟨hx,hy⟩,he⟩,hn⟩
    exact ⟨he,⟨le_of_not_gt fun ha => hn ⟨⟨ha,hy⟩,he⟩,hx⟩,hy⟩
  · rintro ⟨he,⟨hl,hr⟩,hy⟩
    exact ⟨⟨⟨hr,hy⟩,he⟩,fun ha => (not_lt.mpr hl) ha.1.1⟩

theorem EdgeBox.mem (B : EdgeBox) (x : Point n) :
    x ∈ B.sites n ↔ markPoint x ∈ B.carrier := by
  rw [sites,mem_sdiff,slab_mem,slab_mem]
  simp only [carrier,Set.mem_setOf_eq,markPoint,Set.mem_Ico]
  by_cases h : nearest x = B.side
  · simp only [h,true_and,← not_lt (a := tangent B.side x) (b := B.y₀)]
    tauto
  · simp [h]

theorem difference_mean {A B : Finset (Point n)} (h : A ⊆ B) (p : ℝ) :
    regionMean (B \ A) p = regionMean B p - regionMean A p := by
  rw [region_mean,region_mean,region_mean,eq_sub_iff_add_eq,sum_sdiff h]

theorem critical_slab (hd : ∀ᶠ n in atTop, 0 ≤ d n)
    (hv : Tendsto (fun n => windowCoord n (d n)) atTop (𝓝 v))
    (B : EdgeBox) (hY : Y ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun n => regionMean (slab n B.side B.t₀ B.t₁ Y) (d n/n)) atTop
      (𝓝 ((stripConstant criticalC B.t₁ Y - stripConstant criticalC B.t₀ Y)*Real.exp (-v))) := by
  rw [sub_mul]
  refine ((critical_marked hd hv B.side (B.ht.trans B.ht') hY).sub
    (critical_marked hd hv B.side B.ht hY)).congr' (Eventually.of_forall fun n => ?_)
  symm
  apply difference_mean
  intro x hx
  simp only [markedSide,rawSide,mem_filter,mem_univ,true_and] at hx ⊢
  exact ⟨⟨hx.1.1.trans_le B.ht',hx.1.2⟩,hx.2⟩

theorem EdgeBox.mean_limit (B : EdgeBox) (hd : ∀ᶠ n in atTop, 0 ≤ d n)
    (hv : Tendsto (fun n => windowCoord n (d n)) atTop (𝓝 v)) :
    Tendsto (fun n => regionMean (B.sites n) (d n/n)) atTop (𝓝 (B.massAt v)) := by
  rw [massAt,sub_mul]
  refine ((critical_slab hd hv B ⟨B.hy.trans B.hy',B.hu⟩).sub
    (critical_slab hd hv B ⟨B.hy,B.hy'.trans B.hu⟩)).congr' (Eventually.of_forall fun n => ?_)
  symm
  apply difference_mean
  intro x hx
  rw [slab_mem] at hx ⊢
  exact ⟨hx.1,hx.2.1,hx.2.2.trans_le B.hy'⟩

end
end Conditioning.Square
