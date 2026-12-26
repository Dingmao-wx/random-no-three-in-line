import FixedRays

/-! Chord lengths and the limit of the logarithmic correction. -/
namespace Conditioning.Square
open Finset Real Filter Topology RandomGrid
noncomputable section

def capacity (s : ℝ) (d : ℤ) : ℝ :=
  if 0 < d then (1-s)/d.natAbs else if d < 0 then s/d.natAbs else 1

def spanTo (s t : ℝ) (a b : ℤ) := min (capacity s a) (capacity t b)

def chord (s t : ℝ) (v : Ray) :=
  spanTo s t (-v.val.1) (-v.val.2) + spanTo s t v.val.1 v.val.2

variable {s t r : ℝ}

theorem capacity_pos (hs : s ∈ Set.Icc (0:ℝ) 1) (d : ℤ) : 0 ≤ capacity s d := by
  have := hs.1
  have := sub_nonneg.mpr hs.2
  unfold capacity
  split_ifs <;> positivity

theorem capacity_iff (hs : s ∈ Set.Icc (0:ℝ) 1) (hr : 0 ≤ r) (d : ℤ) :
    r ≤ capacity s d ↔ r ≤ 1 ∧ s+r*d ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨hs₁,hs₂⟩ := hs
  rw [Set.mem_Icc]
  rcases lt_trichotomy 0 d with h|h|h
  · have hp : (1:ℝ) ≤ d := by exact_mod_cast (show (1:ℤ) ≤ d by omega)
    have he : (d.natAbs:ℝ) = d := by
      simpa only [Int.cast_natCast] using congrArg (Int.cast : ℤ → ℝ)
        (show (d.natAbs:ℤ) = d by omega)
    rw [capacity,if_pos h,he,le_div_iff₀ (by linarith)]
    constructor
    · intro hh
      have := mul_le_mul_of_nonneg_left hp hr
      exact ⟨by linarith,by linarith,by linarith⟩
    · intro hh; linarith
  · subst d; simp [capacity,hs₁,hs₂]
  · have hp : (d:ℝ) ≤ -1 := by exact_mod_cast (show d ≤ -1 by omega)
    have he : (d.natAbs:ℝ) = -(d:ℝ) := by
      simpa only [Int.cast_natCast,Int.cast_neg] using congrArg (Int.cast : ℤ → ℝ)
        (show (d.natAbs:ℤ) = -d by omega)
    rw [capacity,if_neg (not_lt.mpr h.le),if_pos h,he,le_div_iff₀ (by linarith)]
    constructor
    · intro hh
      have := mul_le_mul_of_nonneg_left hp hr
      exact ⟨by linarith,by linarith,by linarith⟩
    · intro hh; linarith

theorem span_iff (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hr : 0 ≤ r) (a b : ℤ) (hne : a ≠ 0 ∨ b ≠ 0) :
    r ≤ spanTo s t a b ↔ s+r*a ∈ Set.Icc (0:ℝ) 1 ∧ t+r*b ∈ Set.Icc (0:ℝ) 1 := by
  have bound (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) (d : ℤ) (hd : d ≠ 0)
      (h : u+r*d ∈ Set.Icc (0:ℝ) 1) : r ≤ 1 := by
    obtain ⟨h₁,h₂⟩ := h
    obtain ⟨hu₁,hu₂⟩ := hu
    rcases lt_or_gt_of_ne hd with h'|h'
    · have hp : (d:ℝ) ≤ -1 := by exact_mod_cast (show d ≤ -1 by omega)
      linarith [mul_le_mul_of_nonneg_left hp hr]
    · have hp : (1:ℝ) ≤ d := by exact_mod_cast (show (1:ℤ) ≤ d by omega)
      linarith [mul_le_mul_of_nonneg_left hp hr]
  rw [spanTo,le_min_iff,capacity_iff hs hr,capacity_iff ht hr]
  refine ⟨fun h => ⟨h.1.2,h.2.2⟩,fun h => ?_⟩
  have hl := hne.elim (fun ha => bound _ hs _ ha h.1) (fun hb => bound _ ht _ hb h.2)
  exact ⟨⟨hl,h.1⟩,hl,h.2⟩

theorem chord_interval (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) (v : Ray) :
    {r : ℝ | s+r*v.val.1 ∈ Set.Icc (0:ℝ) 1 ∧ t+r*v.val.2 ∈ Set.Icc (0:ℝ) 1} =
    Set.Icc (-spanTo s t (-v.val.1) (-v.val.2)) (spanTo s t v.val.1 v.val.2) := by
  have hne : v.val.1 ≠ 0 ∨ v.val.2 ≠ 0 := by have := v.property.2; omega
  have hn (a b : ℤ) : 0 ≤ spanTo s t a b := le_min (capacity_pos hs a) (capacity_pos ht b)
  ext q
  rw [Set.mem_setOf_eq,Set.mem_Icc (x := q)]
  rcases le_total 0 q with h|h
  · rw [← span_iff hs ht h _ _ hne,and_iff_right (by linarith [hn (-v.val.1) (-v.val.2)])]
  · rw [and_iff_left (h.trans (hn _ _)),neg_le,span_iff hs ht (neg_nonneg.mpr h) _ _
      (by omega)]
    simp

variable {N : ℕ → ℕ}

theorem quotient_limit (hN : Tendsto N atTop atTop) {a : ℕ → ℕ}
    (ha : Tendsto (fun i => (a i:ℝ)/N i) atTop (𝓝 s)) {m : ℕ} (hm : 0 < m) :
    Tendsto (fun i => (↑(a i/m:ℕ):ℝ)/N i) atTop (𝓝 (s/m)) := by
  have h := (ha.div_const (m:ℝ)).sub
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop (tendsto_natCast_atTop_atTop.comp hN))
  rw [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h (ha.div_const _) ?_ ?_
  · filter_upwards with i
    rw [Function.comp_apply,div_right_comm,← sub_div]
    exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr (div_close _ hm)) (by positivity)
  · filter_upwards with i
    rw [div_right_comm (a i:ℝ) (N i:ℝ)]
    exact div_le_div_of_nonneg_right Nat.cast_div_le (by positivity)

theorem room_limit (hN : Tendsto N atTop atTop) (j : ∀ i, Fin (N i))
    (hj : Tendsto (fun i => unitCoord (j i)) atTop (𝓝 s)) (d : ℤ) :
    Tendsto (fun i => (room (j i) d:ℝ)/N i) atTop (𝓝 (capacity s d)) := by
  unfold room capacity
  split_ifs
  · exact quotient_limit hN (other_limit hN j hj) (by omega)
  · exact quotient_limit (a := fun i => (j i).val) hN hj (by omega)
  · apply tendsto_const_nhds.congr
    intro i
    have hn := Nat.zero_lt_of_lt (j i).isLt
    exact (div_self (by positivity : (N i:ℝ) ≠ 0)).symm

theorem ray_limit (hN : Tendsto N atTop atTop) (x : ∀ i, Point (N i))
    (ha : Tendsto (fun i => unitCoord (x i).1) atTop (𝓝 s))
    (hb : Tendsto (fun i => unitCoord (x i).2) atTop (𝓝 t)) (v : Ray) :
    Tendsto (fun i => ((rayBlock (x i) v).card:ℝ)/N i) atTop (𝓝 (chord s t v)) := by
  have h (a b : ℤ) : Tendsto (fun i => (reach (x i) a b:ℝ)/N i) atTop
      (𝓝 (spanTo s t a b)) := by
    apply ((room_limit hN _ ha a).min (room_limit hN _ hb b)).congr
    intro i
    rw [reach,Nat.cast_min,min_div_div_right (by positivity : (0:ℝ) ≤ N i)]
  simp_rw [ray_card,Nat.cast_add,add_div]
  exact (h _ _).add (h _ _)

def correction (p : ℝ) (m : ℕ) :=
  log (factor p m) + p^2 * (m.choose 2:ℝ)

theorem correction_zero (p : ℝ) : correction p 0 = 0 := by
  norm_num [correction,factor]

theorem correction_identity {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1/2) (m : ℕ) :
    correction p m = (↑(m-1:ℕ):ℝ) * remLog (-p) + remLog (↑(m-1:ℕ)*p) := by
  cases m with
  | zero => simp [correction_zero,remLog]
  | succ k =>
    have h : 0 < 1-p := by linarith
    rw [correction,factor_succ,log_mul (pow_pos h _).ne' (by positivity),log_pow,
      Nat.cast_choose_two,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
    unfold remLog
    rw [sub_eq_add_neg (1:ℝ) p]
    ring

theorem correction_abs {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1/2) (m : ℕ) :
    |correction p m| ≤ (2/3)*((m:ℝ)*p)^3 := by
  have h := block_abs ({m} : Finset ℕ) id hp hu
  simp only [prod_singleton,sum_singleton,id] at h
  unfold correction
  exact h.trans_eq (by ring)

theorem correction_limit {p : ℕ → ℝ} {m : ℕ → ℕ} {u : ℝ}
    (hp : Tendsto p atTop (𝓝 0)) (hn : ∀ᶠ i in atTop, 0 ≤ p i)
    (hm : Tendsto (fun i => (m i:ℝ)*p i) atTop (𝓝 u)) :
    Tendsto (fun i => correction (p i) (m i)) atTop (𝓝 (remLog u)) := by
  have hu : 0 ≤ u := le_of_tendsto_of_tendsto tendsto_const_nhds hm
    (hn.mono fun i h => mul_nonneg (Nat.cast_nonneg _) h)
  have hk : Tendsto (fun i => (↑(m i-1:ℕ):ℝ)*p i) atTop (𝓝 u) := by
    have hl := hm.sub hp
    rw [sub_zero] at hl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hm ?_ ?_
    · filter_upwards [hn] with i hi
      have h : (m i:ℝ) ≤ (↑(m i-1:ℕ):ℝ)+1 := by
        exact_mod_cast (show m i ≤ m i-1+1 by omega)
      linarith [mul_le_mul_of_nonneg_right h hi]
    · filter_upwards [hn] with i hi
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) hi
  have hhalf := hp.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)
  have hz : Tendsto (fun i => (↑(m i-1:ℕ):ℝ)*remLog (-(p i))) atTop (𝓝 0) := by
    have h := (hk.mul (hp.pow 2)).const_mul (-(2/3:ℝ))
    norm_num at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
    · filter_upwards [hn,hhalf] with i hi hh
      have hr := (rem_bounds (a := -p i) (b := 0) (by linarith) (by linarith)).2
      rw [show remLog 0 = 0 by norm_num [remLog]] at hr
      linarith [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) (m i-1))]
    · filter_upwards [hn,hhalf] with i hi hh
      have hr := (rem_bounds (a := -p i) (b := 0) (by linarith) (by linarith)).1
      rw [show remLog 0 = 0 by norm_num [remLog]] at hr
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hr
  have hr := (rem_deriv (show -(1/2:ℝ) ≤ u by linarith)).continuousAt.tendsto.comp hk
  have h := hz.add hr
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [hn,hhalf] with i hi hh
  exact (correction_identity hi hh.le _).symm

theorem site_series {n : ℕ} (x : Point n) {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1/2) :
    log (siteProduct x p) + p^2 * siteDegree x =
      ∑' v : Ray, correction p (rayBlock x v).card := by
  rw [← ray_sum x (correction p) (correction_zero p),siteProduct,siteDegree,
    log_prod _ _ (fun _ _ => (factor_positive hp hu _).ne'),Nat.cast_sum,
    mul_sum,← sum_add_distrib]
  rfl

def raySeries (c s t : ℝ) := ∑' v : Ray, remLog (c * chord s t v)

theorem ray_majorant {n : ℕ} (x : Point n) {c C : ℝ} (hc : 0 ≤ c) (hC : c ≤ C)
    (hu : c/n ≤ 1/2) (v : Ray) :
    ‖correction (c/n) (rayBlock x v).card‖ ≤
      ((2/3)*(2*C)^3)*(1/(rayHeight v:ℝ)^3) := by
  rw [Real.norm_eq_abs]
  refine (correction_abs (by positivity) hu _).trans ?_
  have h := mul_le_mul (ray_bound x v) hC hc (by positivity)
  rw [show ((rayBlock x v).card:ℝ)*(c/n) = ((rayBlock x v).card:ℝ)/n*c by ring]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 3)
    (by positivity : 0 ≤ (2/3:ℝ))).trans_eq ?_
  rw [mul_pow,div_pow]
  ring

variable {c : ℕ → ℝ} {c₀ : ℝ}

theorem ray_series_limit (hN : Tendsto N atTop atTop) (x : ∀ i, Point (N i))
    (ha : Tendsto (fun i => unitCoord (x i).1) atTop (𝓝 s))
    (hb : Tendsto (fun i => unitCoord (x i).2) atTop (𝓝 t))
    (hc : Tendsto c atTop (𝓝 c₀)) (hp : 0 < c₀) :
    Summable (fun v : Ray => remLog (c₀ * chord s t v)) ∧
    Tendsto (fun i => log (siteProduct (x i) (c i/N i)) +
      (c i/N i)^2 * siteDegree (x i)) atTop (𝓝 (raySeries c₀ s t)) := by
  have hn (i : ℕ) := Nat.zero_lt_of_lt (x i).1.isLt
  have h₀ : Tendsto (fun i => c i/N i) atTop (𝓝 0) :=
    hc.div_atTop (tendsto_natCast_atTop_atTop.comp hN)
  have hpos := hc.eventually_const_lt hp
  have hhalf := h₀.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)
  let F := fun (i : ℕ) (v : Ray) => correction (c i/N i) (rayBlock (x i) v).card
  have hlim (v : Ray) : Tendsto (fun i => F i v) atTop (𝓝 (remLog (c₀ * chord s t v))) := by
    apply correction_limit h₀ (hpos.mono fun i hi => by positivity)
    apply (hc.mul (ray_limit hN x ha hb v)).congr
    intro i
    ring
  let M := fun v : Ray => ((2/3)*(2*(c₀+1))^3)*(1/(rayHeight v:ℝ)^3)
  have hM : Summable M := height_summable.mul_left _
  have hbd : ∀ᶠ i in atTop, ∀ v : Ray, ‖F i v‖ ≤ M v := by
    filter_upwards [hpos,hhalf,hc.eventually_lt_const (by linarith : c₀ < c₀+1)]
      with i hi hh hh'
    exact ray_majorant (x i) hi.le hh'.le hh.le
  constructor
  · refine Summable.of_norm_bounded M hM ?_
    intro v
    exact le_of_tendsto (hlim v).norm (hbd.mono fun i hi => hi v)
  · apply (tendsto_tsum_of_dominated_convergence (f := F) hM hlim hbd).congr'
    filter_upwards [hpos,hhalf] with i hi hh
    exact (site_series (x i) (by positivity) hh.le).symm

end
end Conditioning.Square
