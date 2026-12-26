import TotientMesh

/-! Spatial limit of the same-ray term, including the boundary of the board. -/
namespace Conditioning.Square
open Finset Real Filter Topology MeasureTheory RandomGrid
noncomputable section

variable {n d : ℕ}

theorem residue_exact (i : Fin n) (hd : 0 < d) :
    (residues d i).card = 1 + i.val/d + (n-1-i.val)/d := by
  let L := (residues d i).filter fun j => j.val < i.val
  let R := (residues d i).filter fun j => ¬ j.val < i.val
  have hL : L.card = (Icc 1 (i.val/d)).card := by
    apply card_bij (fun j _ => (i.val-j.val)/d)
    · intro j hj
      obtain ⟨hr,hj⟩ := mem_filter.mp hj
      have he := (Nat.modEq_iff_dvd' hj.le).mp (Nat.ModEq.symm (mem_filter.mp hr).2)
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) he) hd,
        Nat.div_le_div_right (Nat.sub_le _ _)⟩
    · intro j hj k hk h
      have h' (a : Fin n) (ha : a ∈ L) : (i.val-a.val)/d*d = i.val-a.val := by
        obtain ⟨hr,ha⟩ := mem_filter.mp ha
        exact Nat.div_mul_cancel ((Nat.modEq_iff_dvd' ha.le).mp
          (Nat.ModEq.symm (mem_filter.mp hr).2))
      have he := h' j hj
      rw [h,h' k hk] at he
      have := (mem_filter.mp hj).2
      have := (mem_filter.mp hk).2
      omega
    · intro t ht
      obtain ⟨hl,hu⟩ := mem_Icc.mp ht
      have hm := (Nat.le_div_iff_mul_le hd).mp hu
      have hp := Nat.mul_pos hl hd
      let j : Fin n := ⟨i.val-t*d,by omega⟩
      have h : i.val-j.val = t*d := by dsimp [j]; omega
      have hj : j.val < i.val := by dsimp [j]; omega
      refine ⟨j,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,hj⟩,by rw [h,Nat.mul_div_cancel _ hd]⟩
      exact Nat.ModEq.symm ((Nat.modEq_iff_dvd' hj.le).mpr (by rw [h]; exact dvd_mul_left _ _))
  have hR : R.card = (Icc 0 ((n-1-i.val)/d)).card := by
    apply card_bij (fun j _ => (j.val-i.val)/d)
    · intro j _
      exact mem_Icc.mpr ⟨Nat.zero_le _,Nat.div_le_div_right (by omega)⟩
    · intro j hj k hk h
      have h' (a : Fin n) (ha : a ∈ R) : (a.val-i.val)/d*d = a.val-i.val := by
        obtain ⟨hr,ha⟩ := mem_filter.mp ha
        exact Nat.div_mul_cancel ((Nat.modEq_iff_dvd' (le_of_not_gt ha)).mp (mem_filter.mp hr).2)
      have he := h' j hj
      rw [h,h' k hk] at he
      have := (mem_filter.mp hj).2
      have := (mem_filter.mp hk).2
      omega
    · intro t ht
      have hm := (Nat.le_div_iff_mul_le hd).mp (mem_Icc.mp ht).2
      let j : Fin n := ⟨i.val+t*d,by omega⟩
      have h : j.val-i.val = t*d := by dsimp [j]; omega
      have hj : i.val ≤ j.val := by dsimp [j]; omega
      refine ⟨j,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,not_lt.mpr hj⟩,
        by rw [h,Nat.mul_div_cancel _ hd]⟩
      exact (Nat.modEq_iff_dvd' hj).mpr (by rw [h]; exact dvd_mul_left _ _)
  have he : L.card + R.card = (residues d i).card := by
    simpa only [L,R,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] using
      sum_filter_add_sum_filter_not (residues d i) (fun j => j.val < i.val) (fun _ => (1:ℕ))
  rw [← he,hL,hR,Nat.card_Icc,Nat.card_Icc,add_tsub_cancel_right,Nat.sub_zero]
  omega

def offsetCount (u s : ℝ) : ℕ := 1 + ⌊u/s⌋₊ + ⌊(1-u)/s⌋₊

def spatialKernel (u v s : ℝ) :=
  s * (((offsetCount u s * offsetCount v s - 1 : ℕ):ℝ) - (1/s)^2)

def spatialError (x : Point n) (d : ℕ) :=
  if 2 ≤ d then (d:ℝ)/n * ((((residues d x.1).card * (residues d x.2).card - 1:ℕ):ℝ)
    - ((n:ℝ)/d)^2) else 0

theorem spatial_bound (x : Point n) (d : ℕ) (hd : d ∈ Icc 1 n) :
    |spatialError x d| ≤ 2 := by
  obtain ⟨hd,hn⟩ := mem_Icc.mp hd
  unfold spatialError
  split
  · rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (d:ℝ)/n)]
    refine (mul_le_mul_of_nonneg_left (rectangle_error x hd hn) (by positivity :
      0 ≤ (d:ℝ)/n)).trans_eq ?_
    have h : 0 < n := lt_of_lt_of_le hd hn
    field_simp
    ring
  · norm_num

theorem spatial_identity (x : Point n) :
    ((siteDegree x:ℝ) - crossPairs x)/(n:ℝ)^2 - totientProfile n =
      weighted n (spatialError x) := by
  have hn := Nat.zero_lt_of_lt x.1.isLt
  have he : (Icc 1 n).erase 1 = Icc 2 n := by ext; simp; omega
  rw [weighted,← add_sum_erase _ _ (mem_Icc.mpr ⟨le_rfl,hn⟩),he]
  simp only [spatialError,show ¬2 ≤ (1:ℕ) by decide,if_false,mul_zero,zero_div,zero_add]
  rw [degree_totient,Nat.cast_add,add_sub_cancel_left,Nat.cast_sum,sum_div,
    totientProfile,← sum_sub_distrib]
  apply sum_congr rfl
  intro d hd
  have h := (mem_Icc.mp hd).1
  have hp : 0 < d := by omega
  rw [if_pos h,Nat.cast_mul]
  field_simp
  ring

def noJump (u s : ℝ) := ∀ k : ℕ, k ≠ 0 → s ≠ u/k

theorem noJump_ae (u : ℝ) : ∀ᵐ s ∂unitMeasure, noJump u s := by
  unfold noJump
  apply ae_all_iff.mpr
  intro k
  filter_upwards [avoid_point (u/k)] with s hs
  exact fun _ => hs

variable {N D : ℕ → ℕ} {u v s : ℝ}

theorem floor_stable {a : ℕ → ℕ} (hN : ∀ i, 0 < N i)
    (ha : Tendsto (fun i => (a i:ℝ)/N i) atTop (𝓝 u))
    (hd : Tendsto (fun i => (D i:ℝ)/N i) atTop (𝓝 s))
    (hs : 0 < s) (hj : noJump u s) :
    ∀ᶠ i in atTop, a i / D i = ⌊u/s⌋₊ := by
  have ht : Tendsto (fun i => (a i:ℝ)/D i) atTop (𝓝 (u/s)) := by
    apply (ha.div hd hs.ne').congr
    intro i
    have hn := hN i
    simp only [Pi.div_apply]
    rw [div_div_div_cancel_right₀ (by positivity : (N i:ℝ) ≠ 0)]
  have hu : 0 ≤ u := le_of_tendsto_of_tendsto tendsto_const_nhds ha
    (Eventually.of_forall fun _ => by positivity)
  let k := ⌊u/s⌋₊
  have hl : ∀ᶠ i in atTop, (k:ℝ) ≤ (a i:ℝ)/D i := by
    by_cases hk : k = 0
    · filter_upwards with i
      rw [hk,Nat.cast_zero]
      positivity
    have hlt : (k:ℝ) < u/s := by
      refine lt_of_le_of_ne (Nat.floor_le (div_nonneg hu hs.le)) ?_
      intro he
      apply hj k hk
      rw [eq_div_iff (by positivity : (k:ℝ) ≠ 0),mul_comm]
      exact (eq_div_iff hs.ne').mp he
    exact ht.eventually_const_le hlt
  filter_upwards [hl,ht.eventually_lt_const (Nat.lt_floor_add_one (u/s))] with i h₁ h₂
  simpa only [Nat.floor_div_natCast,Nat.floor_natCast] using
    Nat.floor_eq_on_Ico k ((a i:ℝ)/D i) ⟨h₁,h₂⟩

theorem residue_stable (a : ∀ i, Fin (N i)) (ht : Tendsto N atTop atTop)
    (ha : Tendsto (fun i => ((a i).val:ℝ)/N i) atTop (𝓝 u))
    (hd : Tendsto (fun i => (D i:ℝ)/N i) atTop (𝓝 s))
    (hs : 0 < s) (hj : noJump u s) (hj' : noJump (1-u) s) :
    ∀ᶠ i in atTop, (residues (D i) (a i)).card = offsetCount u s := by
  have hn (i : ℕ) := Nat.zero_lt_of_lt (a i).isLt
  have hz : Tendsto (fun i => 1/(N i:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp ht)
  have hb : Tendsto (fun i => ((N i-1-(a i).val:ℕ):ℝ)/N i) atTop (𝓝 (1-u)) := by
    have hw := ((tendsto_const_nhds (x := (1:ℝ))).sub hz).sub ha
    rw [sub_zero] at hw
    apply hw.congr
    intro i
    have hp := hn i
    have hle : (a i).val ≤ N i - 1 := by have := (a i).isLt; omega
    rw [Nat.cast_sub hle,Nat.cast_sub hp,Nat.cast_one,sub_div,sub_div,
      div_self (by positivity : (N i:ℝ) ≠ 0)]
  filter_upwards [floor_stable (a := fun i => (a i).val) hn ha hd hs hj,
    floor_stable (a := fun i => N i-1-(a i).val) hn hb hd hs hj',
    hd.eventually (lt_mem_nhds hs)] with i h₁ h₂ h₃
  have hp : 0 < D i := Nat.pos_of_ne_zero (by intro h; simp [h] at h₃)
  rw [residue_exact _ hp,h₁,h₂,offsetCount]

theorem spatial_limit (x : ∀ i, Point (N i)) (ht : Tendsto N atTop atTop)
    (ha : Tendsto (fun i => ((x i).1.val:ℝ)/N i) atTop (𝓝 u))
    (hb : Tendsto (fun i => ((x i).2.val:ℝ)/N i) atTop (𝓝 v)) :
    Tendsto (fun i => weighted (N i) (spatialError (x i))) atTop
      (𝓝 ((6/π^2) * ∫ s, spatialKernel u v s ∂unitMeasure)) := by
  have hn (i : ℕ) := Nat.zero_lt_of_lt (x i).1.isLt
  refine weighted_limit hn ht (by norm_num : (0:ℝ) ≤ 2)
    (fun i => spatial_bound (x i)) ?_
  filter_upwards [unit_open,noJump_ae u,noJump_ae (1-u),noJump_ae v,noJump_ae (1-v)]
    with s hs hu hu' hv hv' D hd
  have hs' := hs.1
  have hD : Tendsto (fun i => (D i:ℝ)) atTop atTop := by
    have h := hd.pos_mul_atTop hs' (tendsto_natCast_atTop_atTop.comp ht)
    apply h.congr
    intro i
    have hp := hn i
    exact div_mul_cancel₀ _ (by positivity)
  have hi : Tendsto (fun i => (N i:ℝ)/D i) atTop (𝓝 (1/s)) := by
    rw [one_div]
    simpa only [inv_div] using hd.inv₀ hs'.ne'
  let c : ℝ := ((offsetCount u s * offsetCount v s - 1:ℕ):ℝ)
  apply (hd.mul ((tendsto_const_nhds (x := c)).sub (hi.pow 2))).congr'
  filter_upwards [residue_stable (fun i => (x i).1) ht ha hd hs' hu hu',
    residue_stable (fun i => (x i).2) ht hb hd hs' hv hv',hD.eventually_ge_atTop 2]
    with i h₁ h₂ h₃
  rw [spatialError,if_pos (by exact_mod_cast h₃ : 2 ≤ D i),h₁,h₂]

def degreeProfile (u v : ℝ) :=
  phiConstant - 1 + (6/π^2) * ∫ s, spatialKernel u v s ∂unitMeasure

theorem degree_profile_limit (x : ∀ i, Point (N i)) (ht : Tendsto N atTop atTop)
    (ha : Tendsto (fun i => ((x i).1.val:ℝ)/N i) atTop (𝓝 u))
    (hb : Tendsto (fun i => ((x i).2.val:ℝ)/N i) atTop (𝓝 v)) :
    Tendsto (fun i => ((siteDegree (x i):ℝ) - crossPairs (x i))/(N i:ℝ)^2 -
      (6/π^2)*Real.log (N i:ℝ)) atTop (𝓝 (degreeProfile u v)) := by
  apply ((totient_constant.comp ht).add (spatial_limit x ht ha hb)).congr
  intro i
  simp only [Function.comp_apply,← spatial_identity]
  ring

def edgeD (y : ℝ) := phiConstant - 1 + (6/π^2) *
  ∫ s : ℝ in Set.Ioc 0 1, s * ((1 + (⌊1/s⌋₊:ℝ)) *
    (1 + (⌊y/s⌋₊:ℝ) + (⌊(1-y)/s⌋₊:ℝ)) - 1 - (1/s)^2)

theorem profile_edge (y : ℝ) : degreeProfile 0 y = edgeD y := by
  unfold degreeProfile edgeD spatialKernel unitMeasure
  congr 2
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s _
  have hp : 1 ≤ offsetCount 0 s * offsetCount y s := by
    unfold offsetCount
    exact Nat.mul_pos (by omega) (by omega)
  dsimp only
  rw [Nat.cast_sub hp]
  simp [offsetCount]

theorem edge_same_ray (x : ∀ i, Point (N i)) (ht : Tendsto N atTop atTop)
    (ha : Tendsto (fun i => ((x i).1.val:ℝ)/N i) atTop (𝓝 0))
    (hb : Tendsto (fun i => ((x i).2.val:ℝ)/N i) atTop (𝓝 v)) :
    Tendsto (fun i => ((siteDegree (x i):ℝ) - crossPairs (x i))/(N i:ℝ)^2 -
      (6/π^2)*Real.log (N i:ℝ)) atTop (𝓝 (edgeD v)) := by
  rw [← profile_edge]
  exact degree_profile_limit x ht ha hb

theorem offset_bounds (hu : u ∈ Set.Icc (0:ℝ) 1) (hs : 0 < s) :
    1/s - 1 ≤ (offsetCount u s:ℝ) ∧ (offsetCount u s:ℝ) ≤ 1/s + 1 := by
  have hp := hu.1
  have hq := sub_nonneg.mpr hu.2
  have he : u/s + (1-u)/s = 1/s := by rw [← add_div]; ring_nf
  unfold offsetCount
  push_cast
  constructor
  · linarith [Nat.lt_floor_add_one (u/s),Nat.lt_floor_add_one ((1-u)/s)]
  · linarith [Nat.floor_le (by positivity : 0 ≤ u/s),
      Nat.floor_le (by positivity : 0 ≤ (1-u)/s)]

theorem kernel_bound (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1)
    (hs : s ∈ Set.Ioc (0:ℝ) 1) : |spatialKernel u v s| ≤ 2 := by
  obtain ⟨ha,hb⟩ := offset_bounds hu hs.1
  obtain ⟨hc,hd⟩ := offset_bounds hv hs.1
  have hp : 1 ≤ offsetCount u s * offsetCount v s := by
    unfold offsetCount
    exact Nat.mul_pos (by omega) (by omega)
  have hq : 0 ≤ 1/s - 1 := sub_nonneg.mpr ((one_le_div hs.1).mpr hs.2)
  rw [spatialKernel,Nat.cast_sub hp,Nat.cast_mul,Nat.cast_one,abs_mul,abs_of_pos hs.1]
  have h₂ : s * (2 * (1/s)) = 2 := by have := hs.1; field_simp
  refine (mul_le_mul_of_nonneg_left ?_ hs.1.le).trans_eq h₂
  rw [abs_le]
  constructor
  · linarith [mul_le_mul ha hc hq (by positivity)]
  · have := hs.1
    linarith [mul_le_mul hb hd (by positivity) (by positivity)]

theorem kernel_integrable (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    Integrable (spatialKernel u v) unitMeasure := by
  refine (integrable_const (μ := unitMeasure) (2:ℝ)).mono' ?_ ?_
  · have hm : Monotone (fun t : ℝ => ⌊t⌋₊) := fun _ _ h => Nat.floor_mono h
    have hf (a : ℝ) : Measurable (fun s : ℝ => ⌊a/s⌋₊) :=
      hm.measurable.comp (measurable_const.div measurable_id)
    have ho (a : ℝ) : Measurable (offsetCount a) :=
      (measurable_of_countable (fun z : ℕ × ℕ => 1+z.1+z.2)).comp
        ((hf a).prodMk (hf (1-a)))
    have hp := (measurable_of_countable
      (fun z : ℕ × ℕ => ((z.1*z.2-1:ℕ):ℝ))).comp ((ho u).prodMk (ho v))
    exact (measurable_id.mul (hp.sub
      (((measurable_const (a := (1:ℝ))).div measurable_id).pow_const (2:ℕ)))).aestronglyMeasurable
  · filter_upwards [unit_open] with s hs
    rw [Real.norm_eq_abs]
    exact kernel_bound hu hv ⟨hs.1,hs.2.le⟩

theorem left_degree_limit (x : ∀ i, Point (N i)) (ht : Tendsto N atTop atTop)
    (hx : ∀ i, (x i).1.val = 0)
    (hb : Tendsto (fun i => ((x i).2.val:ℝ)/N i) atTop (𝓝 v)) :
    Tendsto (fun i => (siteDegree (x i):ℝ)/(N i:ℝ)^2 - (6/π^2)*Real.log (N i:ℝ))
      atTop (𝓝 (edgeD v + v*(1-v))) := by
  have hn (i : ℕ) := Nat.zero_lt_of_lt (x i).1.isLt
  have ha : Tendsto (fun i => ((x i).1.val:ℝ)/N i) atTop (𝓝 0) := by simp [hx]
  have hz : Tendsto (fun i => 1/(N i:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp ht)
  have h := ((tendsto_const_nhds (x := (1:ℝ))).sub hz).sub hb
  rw [sub_zero] at h
  apply ((edge_same_ray x ht ha hb).add (hb.mul h)).congr
  intro i
  have hp := hn i
  have hle : (x i).2.val ≤ N i-1 := by have := (x i).2.isLt; omega
  rw [left_cross (hx i),Nat.cast_mul,Nat.cast_sub hle,Nat.cast_sub hp,Nat.cast_one]
  field_simp
  ring

theorem floor_seq {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 u))
    (hu : 0 ≤ u) (hs : 0 < s) (hj : noJump u s) :
    ∀ᶠ i in atTop, ⌊a i/s⌋₊ = ⌊u/s⌋₊ := by
  have ht := ha.div_const s
  let k := ⌊u/s⌋₊
  by_cases hk : k = 0
  · have hl : u/s < 1 := by
      have h := Nat.lt_floor_add_one (u/s)
      change u/s < (k:ℝ) + 1 at h
      simpa [hk] using h
    filter_upwards [ht.eventually_lt_const hl] with i hi
    rw [show ⌊u/s⌋₊ = 0 from hk]
    exact Nat.floor_eq_zero.mpr hi
  have hl : (k:ℝ) < u/s := by
    refine lt_of_le_of_ne (Nat.floor_le (div_nonneg hu hs.le)) ?_
    intro he
    apply hj k hk
    rw [eq_div_iff (by positivity : (k:ℝ) ≠ 0),mul_comm]
    exact (eq_div_iff hs.ne').mp he
  filter_upwards [ht.eventually_const_le hl,
    ht.eventually_lt_const (Nat.lt_floor_add_one (u/s))] with i h₁ h₂
  exact Nat.floor_eq_on_Ico k _ ⟨h₁,h₂⟩

theorem profile_seq {a b : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 u)) (hb : Tendsto b atTop (𝓝 v))
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1)
    (ha' : ∀ i, a i ∈ Set.Icc (0:ℝ) 1) (hb' : ∀ i, b i ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun i => degreeProfile (a i) (b i)) atTop (𝓝 (degreeProfile u v)) := by
  apply Tendsto.const_add
  apply Tendsto.const_mul
  refine tendsto_integral_of_dominated_convergence (fun _ => (2:ℝ))
    (fun i => (kernel_integrable (ha' i) (hb' i)).aestronglyMeasurable)
    (integrable_const _) ?_ ?_
  · intro i
    filter_upwards [unit_open] with s hs
    rw [Real.norm_eq_abs]
    exact kernel_bound (ha' i) (hb' i) ⟨hs.1,hs.2.le⟩
  · filter_upwards [unit_open,noJump_ae u,noJump_ae (1-u),noJump_ae v,noJump_ae (1-v)]
      with s hs h₁ h₂ h₃ h₄
    apply tendsto_const_nhds.congr'
    filter_upwards [floor_seq ha hu.1 hs.1 h₁,
      floor_seq (ha.const_sub 1) (sub_nonneg.mpr hu.2) hs.1 h₂,
      floor_seq hb hv.1 hs.1 h₃,
      floor_seq (hb.const_sub 1) (sub_nonneg.mpr hv.2) hs.1 h₄] with i e₁ e₂ e₃ e₄
    simp only [spatialKernel,offsetCount,e₁,e₂,e₃,e₄]

def unitCoord (a : Fin n) : ℝ := (a.val:ℝ)/n

theorem coord_mem (a : Fin n) : unitCoord a ∈ Set.Icc (0:ℝ) 1 := by
  have hn := Nat.zero_lt_of_lt a.isLt
  unfold unitCoord
  exact ⟨by positivity,(div_le_one (by positivity : (0:ℝ) < n)).mpr (by exact_mod_cast a.isLt.le)⟩

theorem uniform_same_ray {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x : Point n,
      |((siteDegree x:ℝ) - crossPairs x)/(n:ℝ)^2 - (6/π^2)*Real.log (n:ℝ) -
        degreeProfile (unitCoord x.1) (unitCoord x.2)| < ε := by
  by_contra bad
  rw [not_eventually,frequently_atTop] at bad
  push_neg at bad
  choose M hm x hx using bad
  have ht : Tendsto M atTop atTop := tendsto_atTop_mono hm tendsto_id
  let p := fun i => (unitCoord (x i).1,unitCoord (x i).2)
  have hp (i : ℕ) : p i ∈ (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1) :=
    ⟨coord_mem _,coord_mem _⟩
  obtain ⟨⟨a,b⟩,hab,φ,hφ,hp'⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hp
  rw [nhds_prod_eq] at hp'
  have h₁ := degree_profile_limit (N := M ∘ φ) (fun i => x (φ i))
    (ht.comp hφ.tendsto_atTop) hp'.fst hp'.snd
  have h₂ := profile_seq hp'.fst hp'.snd hab.1 hab.2
    (fun i => (hp (φ i)).1) (fun i => (hp (φ i)).2)
  have h := (h₁.sub h₂).abs
  rw [sub_self,abs_zero] at h
  obtain ⟨i,hi⟩ := (h.eventually_lt_const hε).exists
  exact (not_lt.mpr (hx (φ i))) hi

end
end Conditioning.Square
