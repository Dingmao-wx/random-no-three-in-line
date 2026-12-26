import TotientScale
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.ArithmeticFunction
import Mathlib.Analysis.Normed.Group.Tannery

/-! The additive constant of the harmonic totient sum. -/
namespace Conditioning.Square
open Finset Real Filter Topology ArithmeticFunction
noncomputable section

def muWeight (d : ℕ) : ℝ := (moebius d:ℝ)/(d:ℝ)^2

theorem phi_inversion (j : ℕ) (hj : 0 < j) :
    phiTerm j = ∑ r ∈ j.divisorsAntidiagonal, muWeight r.1 * (r.2:ℝ)⁻¹ := by
  have h := (sum_eq_iff_sum_mul_moebius_eq
    (f := fun i => (i.totient:ℝ)) (g := fun i => (i:ℝ))).mp
    (fun n _ => by rw [← Nat.cast_sum,Nat.sum_totient]) j hj
  rw [phiTerm,← h,sum_div]
  apply sum_congr rfl
  rintro ⟨d,k⟩ hr
  obtain ⟨he,hn⟩ := Nat.mem_divisorsAntidiagonal.mp hr
  change d*k = j at he
  have hk : k ≠ 0 := by rintro rfl; simp at he; omega
  rw [← he,Nat.cast_mul,mul_pow]
  simp only [muWeight]
  have hd : d ≠ 0 := by rintro rfl; simp at he; omega
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  field_simp
  ring

theorem divisor_reindex {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → ℕ → M) :
    (∑ d ∈ Icc 1 n, ∑ k ∈ Icc 1 (n/d), f d k) =
      ∑ j ∈ Icc 1 n, ∑ r ∈ j.divisorsAntidiagonal, f r.1 r.2 := by
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun a _ => ⟨a.1*a.2,(a.1,a.2)⟩)
    (fun b _ => ⟨b.2.1,b.2.2⟩) ?_ ?_ (by intros; rfl) ?_ (by intros; rfl)
  · rintro ⟨d,k⟩ h
    simp only [mem_sigma,mem_Icc] at h
    have hp := Nat.mul_pos (show 0 < d from h.1.1) (show 0 < k from h.2.1)
    have hu : k*d ≤ n := (Nat.le_div_iff_mul_le h.1.1).mp h.2.2
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hp,(mul_comm d k).trans_le hu⟩,
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,hp.ne'⟩⟩
  · rintro ⟨j,d,k⟩ h
    simp only [mem_sigma,mem_Icc,Nat.mem_divisorsAntidiagonal] at h
    have hd : 0 < d := Nat.pos_of_dvd_of_pos (dvd_of_mul_right_eq _ h.2.1) h.1.1
    have hk : 0 < k := Nat.pos_of_dvd_of_pos (dvd_of_mul_left_eq _ h.2.1) h.1.1
    have hu : d*k ≤ n := h.2.1.trans_le h.1.2
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hd,(Nat.le_mul_of_pos_right d hk).trans hu⟩,
      mem_Icc.mpr ⟨hk,(Nat.le_div_iff_mul_le hd).mpr ((mul_comm k d).trans_le hu)⟩⟩
  · rintro ⟨j,d,k⟩ h
    simp only [mem_sigma,Nat.mem_divisorsAntidiagonal] at h
    simp [h.2.1]

theorem phi_convolution {n : ℕ} (hn : 0 < n) :
    (∑ d ∈ Icc 1 n, muWeight d * (harmonic (n/d):ℝ)) = 1 + totientProfile n := by
  have hh : 1 + totientProfile n =
      ∑ j ∈ Icc 1 n, ∑ r ∈ j.divisorsAntidiagonal, muWeight r.1 * (r.2:ℝ)⁻¹ := by
    refine Eq.trans (b := ∑ j ∈ Icc 1 n, phiTerm j) ?_
      (sum_congr rfl fun j hj => phi_inversion j (mem_Icc.mp hj).1)
    have he : (Icc 1 n).erase 1 = Icc 2 n := by ext; simp; omega
    rw [← add_sum_erase _ _ (mem_Icc.mpr ⟨le_rfl,hn⟩),he]
    simp [phiTerm,totientProfile]
  rw [hh]
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,mul_sum]
  exact divisor_reindex n (fun d k => muWeight d * (k:ℝ)⁻¹)

theorem divided_harmonic {d : ℕ} (hd : 0 < d) :
    Tendsto (fun n : ℕ => (harmonic (n/d):ℝ) - log (n:ℝ)) atTop
      (𝓝 (eulerMascheroniConstant - log (d:ℝ))) := by
  have ht : Tendsto (fun n : ℕ => n/d) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b*d)] with n hn
    exact (Nat.le_div_iff_mul_le hd).mpr hn
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((tendsto_harmonic_sub_log_add_one.comp ht).sub_const (log (d:ℝ)))
    ((tendsto_harmonic_sub_log.comp ht).sub_const (log (d:ℝ))) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have h := log_le_log (by positivity : (0:ℝ) < n)
      (show (n:ℝ) ≤ d*((↑(n/d:ℕ):ℝ)+1) by exact_mod_cast (Nat.lt_mul_div_succ n hd).le)
    rw [log_mul (by positivity) (by positivity)] at h
    simp only [Function.comp_apply]
    linarith
  · filter_upwards [eventually_ge_atTop d] with n hn
    have hp := Nat.div_pos hn hd
    have h := log_le_log (by positivity : 0 < (d:ℝ)*(↑(n/d:ℕ):ℝ))
      (show (d:ℝ)*↑(n/d:ℕ) ≤ n by exact_mod_cast Nat.mul_div_le n d)
    rw [log_mul (by positivity) (by positivity)] at h
    simp only [Function.comp_apply]
    linarith

theorem mu_bound (d : ℕ) : |muWeight d| ≤ 1/(d:ℝ)^2 := by
  rw [muWeight,abs_div,abs_of_nonneg (sq_nonneg (d:ℝ))]
  exact div_le_div_of_nonneg_right (by exact_mod_cast abs_moebius_le_one (n := d)) (sq_nonneg _)

theorem mu_summable : Summable muWeight := by
  exact Summable.of_norm_bounded _ hasSum_zeta_two.summable fun d => by
    rw [Real.norm_eq_abs]; exact mu_bound d

def phiConstant := ∑' d : ℕ, muWeight d * (eulerMascheroniConstant - log (d:ℝ))

def centered (n d : ℕ) := muWeight d * ((harmonic (n/d):ℝ) - log (n:ℝ))

theorem centered_limit : Tendsto (fun n => ∑' d, centered n d) atTop (𝓝 phiConstant) := by
  have hg := (summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ)<3/2)).mul_left 2
  refine tendsto_tsum_of_dominated_convergence
    (g := fun d : ℕ => muWeight d * (eulerMascheroniConstant - log (d:ℝ)))
    ((hasSum_zeta_two.summable.mul_left 2).add hg) ?_ ?_
  · intro d
    rcases eq_or_ne d 0 with rfl|hd
    · simp [centered,muWeight]
    exact (divided_harmonic (Nat.pos_of_ne_zero hd)).const_mul _
  · filter_upwards [eventually_ge_atTop 1] with n hn
    intro d
    rw [centered,Real.norm_eq_abs,abs_mul]
    rcases eq_or_ne d 0 with rfl|hd
    · simp [muWeight]
    have hp := Nat.pos_of_ne_zero hd
    have hh : |(harmonic (n/d):ℝ) - RandomGrid.logN (n/d)| ≤ 1 := by
      by_cases hz : n/d = 0
      · simp [hz,RandomGrid.logN]
      simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using
        RandomGrid.Directions.harmonic_error (Nat.pos_of_ne_zero hz)
    have hl := RandomGrid.Directions.log_div_bound hn hp
    have h : |(harmonic (n/d):ℝ) - log (n:ℝ)| ≤ 2 + RandomGrid.logN d := by
      change |(harmonic (n/d):ℝ) - RandomGrid.logN n| ≤ _
      rw [abs_le] at hh hl ⊢
      constructor <;> linarith
    refine (mul_le_mul (mu_bound d) h (abs_nonneg _) (by positivity)).trans ?_
    rw [mul_comm,add_mul]
    exact add_le_add le_rfl (RandomGrid.Directions.log_weight hp)

theorem centered_eq {n : ℕ} (hn : 0 < n) :
    (∑' d, centered n d) = 1 + totientProfile n - (∑' d, muWeight d) * log (n:ℝ) := by
  have hs : HasSum (fun d => muWeight d * (harmonic (n/d):ℝ)) (1 + totientProfile n) := by
    rw [← phi_convolution hn]
    apply hasSum_sum_of_ne_finset_zero
    intro d hd
    rw [mem_Icc] at hd
    rcases eq_or_ne d 0 with rfl|h
    · simp [muWeight]
    rw [Nat.div_eq_of_lt (show n < d by omega)]
    simp
  have h := (hs.sub (mu_summable.hasSum.mul_right (log (n:ℝ)))).tsum_eq
  simpa only [centered,mul_sub] using h

theorem centered_profile :
    Tendsto (fun n => 1 + totientProfile n - (∑' d, muWeight d) * log (n:ℝ)) atTop
      (𝓝 phiConstant) := by
  apply centered_limit.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact centered_eq hn

theorem mu_total : (∑' d, muWeight d) = 6/π^2 := by
  have ht : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h := (centered_profile.sub_const 1).div_atTop ht
  have h' : Tendsto (fun n => totientProfile n / log (n:ℝ) - (∑' d, muWeight d)) atTop
      (𝓝 0) := by
    apply h.congr'
    filter_upwards [ht.eventually_gt_atTop 0] with n hn
    field_simp
    ring
  exact (sub_eq_zero.mp (tendsto_nhds_unique (totient_ratio.sub_const _) h')).symm

theorem totient_constant :
    Tendsto (fun n => totientProfile n - (6/π^2)*log (n:ℝ)) atTop (𝓝 (phiConstant-1)) := by
  have h := centered_profile.sub_const 1
  rw [mu_total] at h
  apply h.congr
  intro n
  ring

theorem mu_tail (n : ℕ) :
    |(∑ d ∈ Icc 1 n, muWeight d) - 6/π^2| ≤ 2/((n:ℝ)+1) := by
  let s := Icc 1 n
  have hm := mu_summable.sum_add_tsum_compl (s := s)
  have hz := hasSum_zeta_two.summable.sum_add_tsum_compl (s := s)
  rw [mu_total] at hm
  rw [hasSum_zeta_two.tsum_eq] at hz
  have hh : |∑' d : ↥(↑s : Set ℕ)ᶜ, muWeight d| ≤
      ∑' d : ↥(↑s : Set ℕ)ᶜ, 1/(d.val:ℝ)^2 := by
    rw [← Real.norm_eq_abs]
    exact (mu_summable.subtype _).hasSum.norm_le_of_bounded
      (hasSum_zeta_two.summable.subtype _).hasSum fun d => by
        rw [Real.norm_eq_abs]; exact mu_bound _
  have h := (zetaCut_bounds n).2
  unfold zetaCut at h
  dsimp [s] at hm hz hh
  rw [abs_le] at hh ⊢
  constructor <;> linarith

def triangleCount (m : ℕ) : ℝ := (m:ℝ)*((m:ℝ)+1)/2

theorem triangle_sum (m : ℕ) : (∑ k ∈ Icc 1 m, (k:ℝ)) = triangleCount m := by
  have he : (∑ k ∈ range (m+1), k) = ∑ k ∈ Icc 1 m, k := by
    rw [← sum_range_add_sum_Ico _ (show 1 ≤ m+1 by omega),Nat.Ico_succ_right]
    simp
  have h := sum_range_id_mul_two (m+1)
  rw [he,add_tsub_cancel_right] at h
  have h' : (∑ k ∈ Icc 1 m, (k:ℝ))*2 = ((m:ℝ)+1)*m := by
    rw [← Nat.cast_sum]
    exact_mod_cast h
  unfold triangleCount
  linarith

theorem totient_sum (n : ℕ) :
    (∑ j ∈ Icc 1 n, (j.totient:ℝ)) =
      ∑ d ∈ Icc 1 n, (moebius d:ℝ) * triangleCount (n/d) := by
  simp only [← triangle_sum,mul_sum]
  rw [divisor_reindex n (fun d k => (moebius d:ℝ)*(k:ℝ))]
  symm
  apply sum_congr rfl
  intro j hj
  exact (sum_eq_iff_sum_mul_moebius_eq
    (f := fun i => (i.totient:ℝ)) (g := fun i => (i:ℝ))).mp
    (fun m _ => by rw [← Nat.cast_sum,Nat.sum_totient]) j (mem_Icc.mp hj).1

theorem triangle_bound (n : ℕ) {d : ℕ} (hd : 0 < d) :
    |(moebius d:ℝ) * triangleCount (n/d) - muWeight d * ((n:ℝ)^2/2)| ≤
      (n:ℝ)/2 * (d:ℝ)⁻¹ := by
  let m : ℝ := ↑(n/d:ℕ)
  let r := (n:ℝ)/d
  have hl : m ≤ r := Nat.cast_div_le
  have hm : 0 ≤ m := by unfold m; positivity
  have hu : r ≤ m+1 := by
    rw [show r = (n:ℝ)/d by rfl,div_le_iff₀ (by positivity),mul_comm]
    unfold m
    exact_mod_cast (Nat.lt_mul_div_succ n hd).le
  have he : muWeight d * ((n:ℝ)^2/2) = (moebius d:ℝ) * (r^2/2) := by
    unfold muWeight r
    rw [div_pow]; ring
  rw [he,← mul_sub,abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (show |(moebius d:ℝ)| ≤ 1 by
    exact_mod_cast abs_moebius_le_one (n := d))).trans ?_
  rw [show (n:ℝ)/2 * (d:ℝ)⁻¹ = r/2 by unfold r; ring,abs_le]
  change -(r/2) ≤ m*(m+1)/2 - r^2/2 ∧ m*(m+1)/2 - r^2/2 ≤ r/2
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hu (show 0 ≤ r from hm.trans hl),
      mul_le_mul_of_nonneg_left hu hm]
  · nlinarith

theorem summatory_error {n : ℕ} (hn : 0 < n) :
    |(∑ j ∈ Icc 1 n, (j.totient:ℝ)) - (6/π^2)*((n:ℝ)^2/2)| ≤
      (n:ℝ)/2 * (log (n:ℝ)+3) := by
  have h₁ : |(∑ j ∈ Icc 1 n, (j.totient:ℝ)) -
      (∑ d ∈ Icc 1 n, muWeight d)*((n:ℝ)^2/2)| ≤ (n:ℝ)/2 * (1+log (n:ℝ)) := by
    rw [totient_sum,sum_mul,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
      (fun d hd => triangle_bound n (mem_Icc.mp hd).1)).trans ?_)
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using
      harmonic_le_one_add_log n
  have h₂ := mul_le_mul_of_nonneg_right (mu_tail n) (show 0 ≤ (n:ℝ)^2/2 by positivity)
  have he : 2/((n:ℝ)+1)*((n:ℝ)^2/2) ≤ n := by
    rw [div_mul_div_comm,div_le_iff₀ (by positivity)]
    nlinarith
  rw [← abs_of_nonneg (show 0 ≤ (n:ℝ)^2/2 by positivity),← abs_mul,
    abs_of_nonneg (show 0 ≤ (n:ℝ)^2/2 by positivity)] at h₂
  have h₃ := h₂.trans he
  rw [abs_le] at h₁ h₃ ⊢
  constructor <;> linarith

end
end Conditioning.Square
