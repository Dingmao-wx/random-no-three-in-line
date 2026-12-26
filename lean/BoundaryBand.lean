import StripMass

/-! Four sides with exact allocation of the mass of sites near several edges. -/
namespace Conditioning.Square
open Finset Real Filter Topology MeasureTheory RandomGrid
noncomputable section

variable {n : ℕ} {N : ℕ → ℕ} {c : ℕ → ℝ} {c₀ t y T : ℝ}

def turn : Point n ≃ Point n where
  toFun x := (x.2,x.1.rev)
  invFun x := (x.2.rev,x.1)
  left_inv x := by simp
  right_inv x := by simp

theorem turn_four (x : Point n) : turn (turn (turn (turn x))) = x := by simp [turn]

theorem turn_det (x y z : Point n) : det (turn x) (turn y) (turn z) = det x y z := by
  have h (i : Fin n) : (i.rev.val:ℤ) = n - ((i.val:ℤ)+1) := by
    rw [Fin.val_rev]
    omega
  simp only [det,turn,Equiv.coe_fn_mk,h]
  ring

theorem turn_line (x y : Point n) :
    (punctured x y).map turn.toEmbedding = punctured (turn x) (turn y) := by
  ext z
  obtain ⟨z,rfl⟩ := turn.surjective z
  rw [mem_map_equiv,Equiv.symm_apply_apply,on_line,on_line,turn_det]
  simp only [ne_eq,Equiv.apply_eq_iff_eq]

theorem turn_product (x : Point n) (p : ℝ) : siteProduct (turn x) p = siteProduct x p := by
  symm
  refine prod_bij (fun L _ => L.map turn.toEmbedding) ?_
    (fun _ _ _ _ h => map_injective _ h) ?_ (fun _ _ => by rw [card_map])
  · intro L hL
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hL
    change (punctured x y).map turn.toEmbedding ∈ linesAt (turn x)
    rw [turn_line]
    exact mem_image_of_mem _ (mem_erase.mpr
      ⟨turn.injective.ne (mem_erase.mp hy).1,mem_univ _⟩)
  · intro L hL
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hL
    obtain ⟨z,rfl⟩ := turn.surjective y
    have hz : z ≠ x := fun h => (mem_erase.mp hy).1 (congrArg turn h)
    exact ⟨_,mem_image_of_mem (punctured x) (mem_erase.mpr ⟨hz,mem_univ _⟩),turn_line _ _⟩

def oneSide (T : ℝ) (x : Point n) : ℝ := if depthScale n x.1.val < T then 1 else 0

def multiplicity (T : ℝ) (x : Point n) :=
  oneSide T x + oneSide T (turn x) + oneSide T (turn (turn x)) +
    oneSide T (turn (turn (turn x)))

theorem turn_count (T : ℝ) (x : Point n) : multiplicity T (turn x) = multiplicity T x := by
  unfold multiplicity
  rw [turn_four]
  ring

theorem count_bounds (T : ℝ) (x : Point n) :
    0 ≤ multiplicity T x ∧ (multiplicity T x = 0 ∨ 1 ≤ multiplicity T x) := by
  unfold multiplicity oneSide
  split_ifs <;> norm_num

def boundaryBand (n : ℕ) (T : ℝ) := (univ : Finset (Point n)).filter fun x => 0 < multiplicity T x

theorem mem_band (x : Point n) (T : ℝ) :
    x ∈ boundaryBand n T ↔ depthScale n x.1.val < T ∨ depthScale n x.2.val < T ∨
      depthScale n x.1.rev.val < T ∨ depthScale n x.2.rev.val < T := by
  simp only [boundaryBand,mem_filter,mem_univ,true_and,multiplicity,oneSide,turn,Equiv.coe_fn_mk]
  split_ifs <;> simp_all <;> norm_num

theorem orbit_sum (f : Point n → ℝ) :
    (∑ x : Point n, (f x + f (turn x) + f (turn (turn x)) + f (turn (turn (turn x))))) =
      4 * ∑ x : Point n, f x := by
  have h (g : Point n → ℝ) : (∑ x, g (turn x)) = ∑ x, g x :=
    Fintype.sum_equiv turn _ _ (fun _ => rfl)
  simp only [sum_add_distrib]
  rw [h (fun x => f (turn (turn x))),h (fun x => f (turn x)),h f]
  ring

def share (T p : ℝ) (x : Point n) :=
  oneSide T x * (p * siteProduct x p / multiplicity T x)

theorem band_allocation (n : ℕ) (T p : ℝ) :
    regionMean (boundaryBand n T) p = 4 * ∑ x : Point n, share T p x := by
  rw [region_mean,boundaryBand,sum_filter,← orbit_sum]
  apply sum_congr rfl
  intro x _
  simp only [share,turn_product,turn_count,← add_mul]
  change (if 0 < multiplicity T x then p * siteProduct x p else 0) =
    multiplicity T x * (p * siteProduct x p / multiplicity T x)
  rcases (count_bounds T x).2 with h|h
  · simp [h]
  · have hh := zero_lt_one.trans_le h
    rw [if_pos hh,mul_div_cancel₀ _ hh.ne']

theorem far_side (ht : Tendsto N atTop atTop) (a : ∀ i, Fin (N i))
    (hy : 0 < y) (ha : Tendsto (fun i => unitCoord (a i)) atTop (𝓝 y)) :
    Tendsto (fun i => depthScale (N i) (a i).val) atTop atTop := by
  apply (ha.pos_mul_atTop hy (width_growth ht)).congr
  intro i
  unfold depthScale unitCoord
  ring

theorem reverse_limit (ht : Tendsto N atTop atTop) (a : ∀ i, Fin (N i))
    (ha : Tendsto (fun i => unitCoord (a i)) atTop (𝓝 y)) :
    Tendsto (fun i => unitCoord (a i).rev) atTop (𝓝 (1-y)) := by
  apply (other_limit ht a ha).congr
  intro i
  unfold unitCoord otherSide
  rw [Fin.val_rev]
  congr 2
  omega

theorem single_side (ht : Tendsto N atTop atTop) (a b : ∀ i, Fin (N i))
    (hT : t < T) (hy : y ∈ Set.Ioo (0:ℝ) 1)
    (ha : Tendsto (fun i => depthScale (N i) (a i).val) atTop (𝓝 t))
    (hb : Tendsto (fun i => unitCoord (b i)) atTop (𝓝 y)) :
    ∀ᶠ i in atTop, multiplicity T (a i,b i) = 1 := by
  have h₁ := far_side ht b hy.1 hb
  have h₂ := far_side ht (fun i => (a i).rev) (sub_pos.mpr zero_lt_one)
    (reverse_limit ht a (depth_small ht ha).1)
  have h₃ := far_side ht (fun i => (b i).rev) (sub_pos.mpr hy.2) (reverse_limit ht b hb)
  filter_upwards [ha.eventually_lt_const hT,h₁.eventually_ge_atTop T,
    h₂.eventually_ge_atTop T,h₃.eventually_ge_atTop T] with i hi h₁i h₂i h₃i
  simp only [multiplicity,oneSide,turn,Equiv.coe_fn_mk,if_pos hi,if_neg (not_lt.mpr h₁i),
    if_neg (not_lt.mpr h₂i),if_neg (not_lt.mpr h₃i),add_zero]

def bandStrip (n : ℕ) (d T : ℝ) :=
  stripSum (normalStep n) T fun a : Fin n =>
    stripSum (1/n) 1 fun b : Fin n => siteScale d (a,b) / multiplicity T (a,b)

theorem band_exact (hn : 0 < n) (d T : ℝ) :
    regionMean (boundaryBand n T) (d/n) / meanScale n d = 4 * (d * bandStrip n d T) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  rw [band_allocation,meanScale,Real.rpow_sub hp,Real.rpow_one,mul_div_assoc]
  apply congrArg (fun z : ℝ => 4 * z)
  unfold bandStrip stripSum
  rw [Fintype.sum_prod_type,sum_div,mul_sum,mul_sum]
  apply sum_congr rfl
  intro a _
  simp only [share,oneSide,normalStep,depthScale,mul_one_div,mul_div_assoc]
  by_cases ha : (a.val:ℝ)*(widthScale n / n) < T
  · simp only [ha,if_true,one_mul]
    rw [sum_div,mul_sum,mul_sum,mul_sum]
    apply sum_congr rfl
    intro b _
    have hb : (b.val:ℝ)/n < 1 := (div_lt_one hp).mpr (by exact_mod_cast b.isLt)
    rw [if_pos hb]
    unfold siteScale
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring
  · simp [ha]

theorem share_bound (x : Point n) (d T : ℝ) :
    |siteScale d x / multiplicity T x| ≤ |siteScale d x| := by
  rcases (count_bounds T x).2 with h|h
  · simp [h]
  · rw [abs_div,abs_of_nonneg (zero_le_one.trans h)]
    exact div_le_self (abs_nonneg _) h

theorem band_mean_limit (hN : ∀ i, 0 < N i) (ht : Tendsto N atTop atTop)
    (hc : Tendsto c atTop (𝓝 c₀)) (hp : 0 < c₀) (hT : 0 ≤ T) :
    Tendsto (fun i => regionMean (boundaryBand (N i) T) (c i/N i) / meanScale (N i) (c i))
      atTop (𝓝 (edgeK c₀ * (1 - Real.exp (-(6/π^2)*c₀^2*T)))) := by
  have hb : Tendsto (fun i => bandStrip (N i) (c i) T) atTop
      (𝓝 (∫ t in Set.Ioc 0 T, ∫ y in Set.Ioc 0 1,
        edgeH c₀ y * Real.exp (-(6/π^2)*c₀^2*t))) := by
    refine rectangle_limit
      (P := fun i a b => siteScale (c i) (a,b) / multiplicity T (a,b))
      le_rfl hN ht (normal_cover ht T) (normal_vanish ht)
      (Real.exp_pos (12*(c₀+1)^3+3*(c₀+1)^2)).le ?_ ?_
    · filter_upwards [siteScale_uniform ht hc hp] with i hi a b
      exact (share_bound _ _ _).trans (hi (a,b))
    · intro t ht' y hy a b ha hb
      have h : Tendsto (fun i => depthScale (N i) (a i).val) atTop (𝓝 t) := by
        simpa only [depthScale,normalStep,mul_div_assoc] using ha
      apply (layer_probability ht (fun i => (a i,b i)) ht'.1 hy h hb hc hp).congr'
      filter_upwards [single_side ht a b ht'.2 hy h hb] with i hi
      rw [hi,div_one]
      rfl
  have h := (hc.mul hb).const_mul 4
  rw [strip_eval_integral hp hT zero_le_one,strip_full,← mul_assoc,
    mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)] at h
  simpa only [band_exact (hN _)] using h

def wholeRatio (n : ℕ) (d : ℝ) := regionMean (univ : Finset (Point n)) (d/n) / meanScale n d

theorem band_le_whole (n : ℕ) (d T : ℝ) (hd : 0 ≤ d) (hu : d/n ≤ 1/2)
    (hw : 0 < widthScale n) :
    regionMean (boundaryBand n T) (d/n) / meanScale n d ≤ wholeRatio n d := by
  rw [wholeRatio,region_mean,region_mean]
  apply div_le_div_of_nonneg_right _ (by unfold meanScale; positivity)
  apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
  intro x _ _
  exact mul_nonneg (by positivity) (product_pos (by positivity) hu x).le

theorem whole_lower (hN : ∀ i, 0 < N i) (ht : Tendsto N atTop atTop)
    (hc : Tendsto c atTop (𝓝 c₀)) (hp : 0 < c₀) {r : ℝ} (hr : r < edgeK c₀) :
    ∀ᶠ i in atTop, r < wholeRatio (N i) (c i) := by
  have h : Tendsto (fun T => edgeK c₀ * (1 - Real.exp (-(6/π^2)*c₀^2*T)))
      atTop (𝓝 (edgeK c₀)) := by
    have hh := (strip_exhaust hp).const_mul 4
    simp only [strip_full,← mul_assoc,mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)] at hh
    exact hh
  obtain ⟨T,hT,hT'⟩ := ((eventually_ge_atTop (0:ℝ)).and (h.eventually_const_lt hr)).exists
  have hz : Tendsto (fun i => c i/N i) atTop (𝓝 0) :=
    hc.div_atTop (tendsto_natCast_atTop_atTop.comp ht)
  filter_upwards [(band_mean_limit hN ht hc hp hT).eventually_const_lt hT',
    hc.eventually_const_lt hp,hz.eventually_lt_const (by norm_num : (0:ℝ) < 1/2),
    (width_growth ht).eventually_gt_atTop 0] with i hi hci hzi hwi
  exact hi.trans_le (band_le_whole _ _ T hci.le hzi.le hwi)

end
end Conditioning.Square
