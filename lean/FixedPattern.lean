import PatternTransfer
import GridPattern
import LastIsolate

/-! The whole isolate set has the same asymptotic law in both sampling models. -/
namespace Conditioning.Square
open Finset Real Filter Topology RandomGrid Slices
noncomputable section
open scoped Classical
variable {n : ℕ} {d : ℕ → ℝ} {v c : ℝ}
open Arrival RandomGrid.Scan Decouple

open Pattern

def lowerSize (d : ℕ → ℝ) := sample (shift d (-2))
def upperSize (d : ℕ → ℝ) := sample (shift d 2)

theorem size_bracket (hd : ∀ᶠ n in atTop, 0 ≤ d n)
    (hv : Tendsto (fun n => windowCoord n (d n)) atTop (𝓝 v)) :
    ∀ᶠ n in atTop, 0 < lowerSize d n ∧ lowerSize d n ≤ sample d n ∧
      sample d n ≤ upperSize d n ∧ upperSize d n ≤ Fintype.card (Point n) ∧
      0 < radius n*n ∧ d n/n ∈ Set.Icc (0:ℝ) 1 ∧
      (lowerSize d n:ℝ)+radius n*n ≤ Fintype.card (Point n)*(d n/n) ∧
      Fintype.card (Point n)*(d n/n)+radius n*n ≤ upperSize d n := by
  have ht := window_parameter hd hv
  have hl := shift_limit ht (-2)
  have hr := shift_limit ht 2
  have hu := ht.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [sample_valid critical_pos hl,sample_valid critical_pos hr,
    hl.eventually_const_lt critical_pos,eventually_gt_atTop 0,hd,
    hu.eventually_lt_const zero_lt_one] with n ha hb hp hn hpn hq
  have hs := radius_size hn
  have h₁ : (lowerSize d n:ℝ) ≤ shift d (-2) n * n := Nat.floor_le (by positivity)
  have h₂ : shift d 2 n * n < (upperSize d n:ℝ)+1 := Nat.lt_floor_add_one _
  have he : Fintype.card (Point n)*(d n/n) = d n*n := by
    simpa only [card_univ] using size_mean n (d n)
  unfold shift at h₁ h₂
  have hm : (sample d n:ℝ) ≤ d n*n := Nat.floor_le (by positivity)
  have hm' : d n*n < (sample d n:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨ha.1,?_,?_,hb.2,by linarith,⟨by positivity,hq.le⟩,?_,?_⟩
  · exact_mod_cast (show (lowerSize d n:ℝ) ≤ sample d n by linarith)
  · exact_mod_cast (show (sample d n:ℝ) ≤ upperSize d n by linarith)
  · linarith
  · linarith

theorem budget_zero (hd : ∀ᶠ n in atTop, 0 ≤ d n)
    (hv : Tendsto (fun n => windowCoord n (d n)) atTop (𝓝 v)) :
    Tendsto (fun n => Arrival.budget (triples n) (lowerSize d n) (upperSize d n))
      atTop (𝓝 0) := by
  have h := window_parameter hd hv
  have hp (a : ℝ) : ∀ᶠ n in atTop, 0 ≤ shift d a n :=
    ((shift_limit h a).eventually_const_lt critical_pos).mono fun _ hi => hi.le
  have hm (a : ℝ) := fixed_critical_mean (hp a) (shift_window hd hv a)
  have hs (a : ℝ) := sample_limit critical_pos (shift_limit h a)
  have ht := ((hm (-2)).sub (hm 2)).add ((((hs 2).sub (hs (-2))).mul
    (scaled_birth (hp (-2)) (shift_window hd hv (-2)))).const_mul 2)
  rw [sub_self,sub_self,zero_mul,mul_zero,zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [size_bracket hd hv,eventually_gt_atTop 0] with n h₁ hn
  rw [Arrival.budget,Nat.cast_sub (h₁.2.1.trans h₁.2.2.1),← sub_div]
  have hc (x y : ℝ) : x/n * (n*y) = x*y := by
    rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  rw [hc,← mul_assoc]
  rfl

theorem sample_tail_zero (hd : ∀ᶠ n in atTop, 0 ≤ d n)
    (hv : Tendsto (fun n => windowCoord n (d n)) atTop (𝓝 v)) :
    Tendsto (fun n : ℕ => 2/(radius n*n)^2*(Fintype.card (Point n)*(d n/n)))
      atTop (𝓝 0) := by
  have ht := ((window_parameter hd hv).const_mul 2).div_atTop
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/4)).comp tendsto_natCast_atTop_atTop)
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hs : Fintype.card (Point n)*(d n/n) = d n*n := by
    simpa only [card_univ] using size_mean n (d n)
  have he : ((n:ℝ)^(1/8:ℝ))^2*(n:ℝ)^(3/4:ℝ) = n := by
    rw [← Real.rpow_mul_natCast (by positivity),← Real.rpow_add (by positivity)]
    norm_num
  simp only [Function.comp_apply,hs,radius]
  field_simp
  linear_combination -2*d n*n * he

theorem transfer_test (hd : ∀ᶠ n in atTop, 0 ≤ d n)
    (hv : Tendsto (fun n => windowCoord n (d n)) atTop (𝓝 v))
    (g : ∀ n, Finset (Point n) → ℝ) (hg : ∀ n S, |g n S| ≤ 1) :
    Tendsto (fun n => evaluate (fixedWeight (Point n) (sample d n)) (iso (triples n)) (g n) -
      evaluate (bernWeight univ (d n/n)) (iso (triples n)) (g n)) atTop (𝓝 0) := by
  have ht := ((budget_zero hd hv).const_mul 2).add (sample_tail_zero hd hv)
  rw [mul_zero,zero_add] at ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [size_bracket hd hv] with n h
  obtain ⟨ha,ham,hmb,hb,hδ,hp,hl,hr⟩ := h
  rw [Real.norm_eq_abs]
  exact transfer_bound (triples n) (hg n) hp.1 hp.2 hδ ha ham hmb hb hl hr

theorem sampling_pattern_tv (hd : ∀ᶠ n in atTop, 0 ≤ d n)
    (hv : Tendsto (fun n => windowCoord n (d n)) atTop (𝓝 v)) :
    Tendsto (fun n => Pattern.distance (fixedWeight (Point n) (sample d n)) (iso (triples n))
      (bernWeight univ (d n/n)) (iso (triples n))) atTop (𝓝 0) :=
  distance_limit (transfer_test hd hv)

theorem fixed_pattern_tv (hd : ∀ᶠ n in atTop, 0 ≤ d n)
    (hv : Tendsto (fun n => windowCoord n (d n)) atTop (𝓝 v)) :
    Tendsto (fun n => Pattern.distance (fixedWeight (Point n) (sample d n)) (iso (triples n))
      (fieldWeight (siteProb (d n/n))) id) atTop (𝓝 0) := by
  apply distance_limit
  intro g hg
  have he := (transfer_test hd hv g hg).add (independent_test_limit (half_pos critical_pos)
    (window_compact hd hv) (critical_mean hd hv) g hg)
  simpa only [sub_add_sub_cancel,zero_add] using he

end
end Conditioning.Square
