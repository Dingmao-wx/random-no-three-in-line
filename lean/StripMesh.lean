import TotientMesh

/-! Integration of bounded triangular arrays on a shrinking rectangular mesh. -/
namespace Conditioning.Square
open Finset Filter Topology MeasureTheory
noncomputable section

variable {n : ℕ} {w T s B : ℝ} {f : Fin n → ℝ}

def stripSum (w T : ℝ) (f : Fin n → ℝ) :=
  w * ∑ j : Fin n, if (j.val:ℝ)*w < T then f j else 0

def stripStep (w T : ℝ) (f : Fin n → ℝ) (s : ℝ) :=
  ∑ j : Fin n, (cell w (j.val+1)).indicator
    (fun _ => if (j.val:ℝ)*w < T then f j else 0) s

theorem strip_integrable (w T : ℝ) (f : Fin n → ℝ) : Integrable (stripStep w T f) := by
  apply integrable_finset_sum
  intro j _
  exact (integrable_indicator_iff measurableSet_Ioc).mpr
    (integrableOn_const.mpr (Or.inr measure_Ioc_lt_top))

theorem strip_integral (hw : 0 < w) (T : ℝ) (f : Fin n → ℝ) :
    (∫ s, stripStep w T f s) = stripSum w T f := by
  unfold stripStep stripSum
  rw [integral_finset_sum (f := fun j : Fin n => (cell w (j.val+1)).indicator
    (fun _ => if (j.val:ℝ)*w < T then f j else 0))
    _ (fun _ _ => (integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const.mpr (Or.inr measure_Ioc_lt_top))),mul_sum]
  apply sum_congr rfl
  intro j _
  rw [cell,integral_indicator measurableSet_Ioc,setIntegral_const,Real.volume_real_Ioc,
    smul_eq_mul,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
    add_sub_cancel_left,max_eq_left hw.le]

theorem strip_eval (hw : 0 < w) (j : Fin n) (hj : s ∈ cell w (j.val+1)) :
    stripStep w T f s = if (j.val:ℝ)*w < T then f j else 0 := by
  unfold stripStep
  rw [sum_eq_single_of_mem j (mem_univ j),Set.indicator_of_mem hj]
  intro k _ hne
  apply Set.indicator_of_not_mem
  intro hk
  have he := ((cell_iff hw (by omega : 1 ≤ k.val+1)).mp hk).symm.trans
    ((cell_iff hw (by omega : 1 ≤ j.val+1)).mp hj)
  exact hne (Fin.ext (Nat.add_right_cancel he))

theorem strip_cases (hw : 0 < w) (T : ℝ) (f : Fin n → ℝ) (s : ℝ) :
    stripStep w T f s = 0 ∨ ∃ j : Fin n, (j.val:ℝ)*w < T ∧
      s ∈ Set.Ioc 0 (T+w) ∧ stripStep w T f s = f j := by
  by_cases h : ∃ j : Fin n, s ∈ cell w (j.val+1)
  · obtain ⟨j,hj⟩ := h
    rw [strip_eval hw j hj]
    by_cases ht : (j.val:ℝ)*w < T
    · right
      simp only [cell,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,add_mul,one_mul] at hj
      exact ⟨j,ht,⟨lt_of_le_of_lt (by positivity) hj.1,
        hj.2.trans (add_le_add_right ht.le _)⟩,if_pos ht⟩
    · exact Or.inl (if_neg ht)
  · left
    exact sum_eq_zero fun j _ => Set.indicator_of_not_mem (fun hj => h ⟨j,hj⟩) _

theorem strip_bound (hw : 0 < w) (hB : 0 ≤ B) (hf : ∀ j, |f j| ≤ B) (s : ℝ) :
    ‖stripStep w T f s‖ ≤ (Set.Ioc (0:ℝ) (T+w)).indicator (fun _ => B) s := by
  rcases strip_cases hw T f s with hz|⟨j,_,hs,he⟩
  · rw [hz,norm_zero]
    exact Set.indicator_nonneg (fun _ _ => hB) _
  · rw [he,Set.indicator_of_mem hs,Real.norm_eq_abs]
    exact hf j

theorem strip_sum_bound (hw : 0 < w) (hB : 0 ≤ B) (hf : ∀ j, |f j| ≤ B) (T : ℝ) :
    |stripSum w T f| ≤ w * ((n:ℝ)*B) := by
  rw [stripSum,abs_mul,abs_of_pos hw]
  apply mul_le_mul_of_nonneg_left _ hw.le
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin n, B := by
      apply sum_le_sum
      intro j _
      split
      · exact hf _
      · simpa using hB
    _ = _ := by simp

theorem strip_pick (hw : 0 < w) (hs : 0 < s) (hu : s ≤ (n:ℝ)*w) :
    ∃ j : Fin n, s ∈ cell w (j.val+1) := by
  have hp : 0 < ⌈s/w⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hb : ⌈s/w⌉₊ ≤ n := Nat.ceil_le.mpr ((div_le_iff₀ hw).mpr hu)
  exact ⟨⟨⌈s/w⌉₊-1,by omega⟩,(cell_iff hw (Nat.succ_pos _)).mpr
    (Nat.sub_add_cancel hp).symm⟩

variable {N : ℕ → ℕ} {W : ℕ → ℝ} {F : ∀ i, Fin (N i) → ℝ} {g : ℝ → ℝ}

theorem strip_pointwise (hN : ∀ i, 0 < N i)
    (hw : ∀ᶠ i in atTop, 0 < W i ∧ T ≤ (N i:ℝ)*W i)
    (hz : Tendsto W atTop (𝓝 0)) (hs : s ∈ Set.Ioo 0 T)
    (hl : ∀ j : ∀ i, Fin (N i), Tendsto (fun i => ((j i).val:ℝ)*W i) atTop (𝓝 s) →
      Tendsto (fun i => F i (j i)) atTop (𝓝 (g s))) :
    Tendsto (fun i => stripStep (W i) T (F i) s) atTop (𝓝 (g s)) := by
  have h (i : ℕ) : ∃ j : Fin (N i), 0 < W i ∧ T ≤ (N i:ℝ)*W i →
      s ∈ cell (W i) (j.val+1) := by
    by_cases hi : 0 < W i ∧ T ≤ (N i:ℝ)*W i
    · obtain ⟨j,hj⟩ := strip_pick hi.1 hs.1 (hs.2.le.trans hi.2)
      exact ⟨j,fun _ => hj⟩
    · exact ⟨⟨0,hN i⟩,fun hx => (hi hx).elim⟩
  choose j hj using h
  have hb : ∀ᶠ i in atTop, ((j i).val:ℝ)*W i < s ∧ s ≤ ((j i).val:ℝ)*W i + W i := by
    filter_upwards [hw] with i hi
    simpa only [cell,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,add_mul,one_mul,Set.mem_Ioc]
      using hj i hi
  have hx : Tendsto (fun i => ((j i).val:ℝ)*W i) atTop (𝓝 s) := by
    have h₀ := hz.const_sub s
    rw [sub_zero] at h₀
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h₀ tendsto_const_nhds
      (hb.mono fun _ hi => sub_le_iff_le_add.mpr hi.2) (hb.mono fun _ hi => hi.1.le)
  apply (hl j hx).congr'
  filter_upwards [hw,hb] with i hi hbj
  rw [strip_eval hi.1 (j i) (hj i hi),if_pos (hbj.1.trans hs.2)]

theorem strip_limit (hN : ∀ i, 0 < N i)
    (hw : ∀ᶠ i in atTop, 0 < W i ∧ T ≤ (N i:ℝ)*W i)
    (hz : Tendsto W atTop (𝓝 0)) (hB : 0 ≤ B)
    (hf : ∀ᶠ i in atTop, ∀ j, |F i j| ≤ B)
    (hl : ∀ s ∈ Set.Ioo 0 T, ∀ j : ∀ i, Fin (N i),
      Tendsto (fun i => ((j i).val:ℝ)*W i) atTop (𝓝 s) →
      Tendsto (fun i => F i (j i)) atTop (𝓝 (g s))) :
    Tendsto (fun i => stripSum (W i) T (F i)) atTop (𝓝 (∫ s in Set.Ioc 0 T, g s)) := by
  rw [← integral_indicator measurableSet_Ioc]
  have h : Tendsto (fun i => ∫ s, stripStep (W i) T (F i) s) atTop
      (𝓝 (∫ s, (Set.Ioc 0 T).indicator g s)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      ((Set.Ioc (0:ℝ) (T+1)).indicator (fun _ => B))
      (Eventually.of_forall (fun _ => (strip_integrable _ _ _).aestronglyMeasurable))
      ?_ ((integrable_indicator_iff measurableSet_Ioc).mpr
        (integrableOn_const.mpr (Or.inr measure_Ioc_lt_top))) ?_
    · filter_upwards [hw,hf,hz.eventually_lt_const zero_lt_one] with i hi hfi hi'
      apply Eventually.of_forall
      intro s
      refine (strip_bound (T := T) hi.1 hB hfi s).trans ?_
      by_cases hs : s ∈ Set.Ioc 0 (T+W i)
      · rw [Set.indicator_of_mem hs,Set.indicator_of_mem
          (show s ∈ Set.Ioc 0 (T+1) from ⟨hs.1,hs.2.trans (add_le_add_left hi'.le T)⟩)]
      · rw [Set.indicator_of_not_mem hs]
        exact Set.indicator_nonneg (fun _ _ => hB) _
    · have hn : ∀ᵐ s : ℝ, s ≠ T := by rw [ae_iff]; simp
      filter_upwards [hn] with s hs
      by_cases he : s ∈ Set.Ioc 0 T
      · rw [Set.indicator_of_mem he]
        exact strip_pointwise hN hw hz ⟨he.1,lt_of_le_of_ne he.2 hs⟩ (hl s ⟨he.1,lt_of_le_of_ne he.2 hs⟩)
      rw [Set.indicator_of_not_mem he]
      apply tendsto_const_nhds.congr'
      have hne : ∀ᶠ i in atTop, s ∉ Set.Ioc 0 (T+W i) := by
        by_cases hp : 0 < s
        · have hu : T < s := lt_of_not_ge fun h => he ⟨hp,h⟩
          filter_upwards [hz.eventually_lt_const (sub_pos.mpr hu)] with i hi
          exact fun h => by linarith [h.2]
        · exact Eventually.of_forall fun _ h => hp h.1
      filter_upwards [hw,hne] with i hi hni
      rcases strip_cases hi.1 T (F i) s with h0|⟨_,_,hm,_⟩
      · exact h0.symm
      · exact (hni hm).elim
  exact h.congr' (hw.mono fun _ hi => strip_integral hi.1 _ _)

/-- Rectangles with moving normal spacing and unit tangential extent. -/
theorem rectangle_limit {Y : ℝ} (hY : Y ≤ 1) (hN : ∀ i, 0 < N i)
    (ht : Tendsto N atTop atTop)
    (hw : ∀ᶠ i in atTop, 0 < W i ∧ T ≤ (N i:ℝ)*W i)
    (hz : Tendsto W atTop (𝓝 0)) (hB : 0 ≤ B)
    {P : ∀ i, Fin (N i) → Fin (N i) → ℝ} {G : ℝ → ℝ → ℝ}
    (hf : ∀ᶠ i in atTop, ∀ a b, |P i a b| ≤ B)
    (hl : ∀ t ∈ Set.Ioo 0 T, ∀ y ∈ Set.Ioo 0 Y, ∀ a b : ∀ i, Fin (N i),
      Tendsto (fun i => ((a i).val:ℝ)*W i) atTop (𝓝 t) →
      Tendsto (fun i => ((b i).val:ℝ)/N i) atTop (𝓝 y) →
      Tendsto (fun i => P i (a i) (b i)) atTop (𝓝 (G t y))) :
    Tendsto (fun i => stripSum (W i) T fun a => stripSum (1/N i) Y (P i a))
      atTop (𝓝 (∫ t in Set.Ioc 0 T, ∫ y in Set.Ioc 0 Y, G t y)) := by
  have hp (i : ℕ) : (0:ℝ) < N i := by exact_mod_cast hN i
  have he (i : ℕ) : (N i:ℝ)*(1/N i) = 1 := mul_one_div_cancel (hp i).ne'
  refine strip_limit hN hw hz hB ?_ ?_
  · filter_upwards [hf] with i hi a
    have h := strip_sum_bound (one_div_pos.mpr (hp i)) hB (hi a) Y
    rwa [← mul_assoc,mul_comm (1/(N i:ℝ)),he,one_mul] at h
  · intro t hT a ha
    have hu : Tendsto (fun i => (1:ℝ)/N i) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp ht)
    refine strip_limit hN (Eventually.of_forall fun i =>
      ⟨one_div_pos.mpr (hp i),hY.trans_eq (he i).symm⟩) hu hB
      (hf.mono fun i hi => hi (a i)) ?_
    intro y hy b hb
    apply hl t hT y hy a b ha
    simpa only [mul_one_div] using hb

end
end Conditioning.Square
