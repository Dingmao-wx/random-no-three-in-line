import RayDegree

/-! A finite convolution argument for the leading coefficient of the same-ray degree.
The profile starts at d = 2, since the apex itself is excluded. -/
namespace Conditioning.Square
open Finset RandomGrid Real Filter Topology
noncomputable section

def zetaCut (m : ℕ) : ℝ := ∑ k ∈ Icc 1 m, 1/(k:ℝ)^2

theorem zetaCut_bounds (m : ℕ) :
    zetaCut m ≤ π^2/6 ∧ π^2/6 ≤ zetaCut m + 2/((m:ℝ)+1) := by
  constructor
  · rw [← hasSum_zeta_two.tsum_eq]
    exact hasSum_zeta_two.summable.sum_le_tsum _ (fun _ _ => by positivity)
  · apply le_of_tendsto hasSum_zeta_two.tendsto_sum_nat
    filter_upwards [eventually_ge_atTop (m+1)] with N hN
    rw [← sum_range_add_sum_Ico _ hN]
    have he : (∑ i ∈ range (m+1), 1/(i:ℝ)^2) = zetaCut m := by
      rw [← sum_range_add_sum_Ico _ (show 1 ≤ m+1 by omega),Nat.Ico_succ_right]
      simp [zetaCut]
    rw [he]
    refine add_le_add le_rfl ?_
    have hi : Ico (m+1) N = Icc (m+1) (N-1) := by ext; simp; omega
    rw [hi]
    exact squares_bound m _ (by omega)

def phiTerm (d : ℕ) : ℝ := (d.totient:ℝ)/(d:ℝ)^2

theorem harmonic_convolution (n : ℕ) :
    (∑ d ∈ Icc 1 n, phiTerm d * zetaCut (n/d)) = (harmonic n:ℝ) := by
  have hh : (harmonic n:ℝ) =
      ∑ j ∈ Icc 1 n, ∑ d ∈ j.divisors, (d.totient:ℝ)/(j:ℝ)^2 := by
    simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
    apply sum_congr rfl
    intro j hj
    have hp : 0 < j := (mem_Icc.mp hj).1
    rw [← sum_div,← Nat.cast_sum,Nat.sum_totient]
    field_simp
    ring
  rw [hh]
  simp only [zetaCut,mul_sum]
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun a _ => ⟨a.2*a.1,a.1⟩) (fun b _ => ⟨b.2,b.1/b.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨d,k⟩ h
    simp only [mem_sigma,mem_Icc] at h
    have hp := Nat.mul_pos (show 0 < k from h.2.1) (show 0 < d from h.1.1)
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hp,(Nat.le_div_iff_mul_le h.1.1).mp h.2.2⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_left _ _,hp.ne'⟩⟩
  · rintro ⟨j,d⟩ h
    simp only [mem_sigma,mem_Icc,Nat.mem_divisors] at h
    have hd := Nat.pos_of_dvd_of_pos h.2.1 h.1.1
    have hle := Nat.le_of_dvd h.1.1 h.2.1
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hd,hle.trans h.1.2⟩,
      mem_Icc.mpr ⟨Nat.div_pos hle hd,Nat.div_le_div_right h.1.2⟩⟩
  · rintro ⟨d,k⟩ h
    simp only [mem_sigma,mem_Icc] at h
    simp [Nat.mul_div_cancel _ (show 0 < d from h.1.1)]
  · rintro ⟨j,d⟩ h
    simp only [mem_sigma,Nat.mem_divisors] at h
    simp [Nat.div_mul_cancel h.2.1]
  · rintro ⟨d,k⟩ _
    simp only [phiTerm,Nat.cast_mul,mul_pow]
    ring

theorem dilation_loss {n d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    phiTerm d * (π^2/6 - zetaCut (n/d)) ≤ 2/(n:ℝ) := by
  have hc : phiTerm d ≤ 1/(d:ℝ) := by
    have ht : (d.totient:ℝ) ≤ d := by exact_mod_cast Nat.totient_le d
    unfold phiTerm
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,pow_two]
    exact mul_le_mul_of_nonneg_right ht (by positivity)
  have hz := zetaCut_bounds (n/d)
  have hl : (n:ℝ) ≤ d * ((↑(n/d:ℕ):ℝ)+1) := by
    exact_mod_cast (Nat.lt_mul_div_succ n hd).le
  refine (mul_le_mul hc (show π^2/6 - zetaCut (n/d) ≤ 2/((↑(n/d:ℕ):ℝ)+1) by
    linarith [hz.2]) (sub_nonneg.mpr hz.1) (by positivity)).trans ?_
  rw [div_mul_div_comm,one_mul]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hl

theorem harmonic_sandwich {n : ℕ} (hn : 0 < n) :
    (harmonic n:ℝ) ≤ (1+totientProfile n)*(π^2/6) ∧
    (1+totientProfile n)*(π^2/6) ≤ (harmonic n:ℝ) + 2 := by
  have hs : (∑ d ∈ Icc 1 n, phiTerm d) = 1+totientProfile n := by
    have he : (Icc 1 n).erase 1 = Icc 2 n := by ext; simp; omega
    rw [← add_sum_erase _ _ (mem_Icc.mpr ⟨le_rfl,hn⟩),he]
    simp [phiTerm,totientProfile]
  rw [← hs,← harmonic_convolution,sum_mul]
  constructor
  · exact sum_le_sum fun d _ =>
      mul_le_mul_of_nonneg_left (zetaCut_bounds _).1 (by unfold phiTerm; positivity)
  · rw [← sub_le_iff_le_add',← sum_sub_distrib]
    calc
      _ ≤ ∑ _d ∈ Icc 1 n, 2/(n:ℝ) := by
        apply sum_le_sum
        intro d hd
        rw [← mul_sub]
        exact dilation_loss hn (mem_Icc.mp hd).1
      _ = 2 := by
        rw [sum_const,nsmul_eq_mul,Nat.card_Icc,add_tsub_cancel_right]
        field_simp

theorem totient_error {n : ℕ} (hn : 0 < n) :
    |totientProfile n - (6/π^2) * log (n:ℝ)| ≤ 1 := by
  obtain ⟨hlo,hhi⟩ := harmonic_sandwich hn
  have hl : log (n:ℝ) ≤ (harmonic n:ℝ) :=
    (log_le_log (by positivity) (show (n:ℝ) ≤ ↑(n+1:ℕ) by
      exact_mod_cast Nat.le_succ n)).trans (log_add_one_le_harmonic n)
  have hu := harmonic_le_one_add_log n
  have hp : 9 ≤ π^2 := by nlinarith [pi_gt_three]
  rw [abs_le,← mul_div_right_comm]
  constructor
  · rw [le_sub_comm,div_le_iff₀ (by positivity)]
    linarith
  · rw [sub_le_comm,le_div_iff₀ (by positivity)]
    linarith

theorem degree_main {n : ℕ} (x : Point n) :
    |(siteDegree x:ℝ) - crossPairs x - (n:ℝ)^2 * ((6/π^2) * log (n:ℝ))| ≤
      3*(n:ℝ)^2 := by
  have h := mul_le_mul_of_nonneg_left (totient_error (Nat.zero_lt_of_lt x.1.isLt))
    (sq_nonneg (n:ℝ))
  rw [← abs_of_nonneg (sq_nonneg (n:ℝ)),← abs_mul,abs_of_nonneg (sq_nonneg (n:ℝ))] at h
  have hd := degree_error x
  rw [abs_le] at h hd ⊢
  constructor <;> linarith

theorem site_main {n : ℕ} (x : Point n) {c : ℝ} (hc : 0 ≤ c) (hu : c/n ≤ 1/2) :
    |log (siteProduct x (c/n)) + (c/n)^2 * crossPairs x + (6*c^2/π^2) * log (n:ℝ)|
      ≤ 12*c^3 + 3*c^2 := by
  have h := mul_le_mul_of_nonneg_left (totient_error (Nat.zero_lt_of_lt x.1.isLt))
    (sq_nonneg c)
  rw [← abs_of_nonneg (sq_nonneg c),← abs_mul,abs_of_nonneg (sq_nonneg c)] at h
  have hs := site_profile x hc hu
  rw [show 6*c^2/π^2 = c^2*(6/π^2) by ring]
  rw [abs_le] at h hs ⊢
  constructor <;> linarith

theorem edge_main {n : ℕ} {x : Point n} (hx : x.1.val = 0) {c : ℝ}
    (hc : 0 ≤ c) (hu : c/n ≤ 1/2) :
    |log (siteProduct x (c/n)) + (6*c^2/π^2) * log (n:ℝ)| ≤ 12*c^3 + (13/4)*c^2 := by
  have h := mul_le_mul_of_nonneg_left (totient_error (Nat.zero_lt_of_lt x.1.isLt))
    (sq_nonneg c)
  rw [← abs_of_nonneg (sq_nonneg c),← abs_mul,abs_of_nonneg (sq_nonneg c)] at h
  have hs := left_profile hx hc hu
  rw [show 6*c^2/π^2 = c^2*(6/π^2) by ring]
  rw [abs_le] at h hs ⊢
  constructor <;> linarith

theorem edge_power {n : ℕ} {x : Point n} (hx : x.1.val = 0) {c : ℝ}
    (hc : 0 ≤ c) (hu : c/n ≤ 1/2) :
    Real.exp (-(12*c^3 + (13/4)*c^2)) * (n:ℝ)^(-(6*c^2/π^2)) ≤ siteProduct x (c/n) ∧
    siteProduct x (c/n) ≤ Real.exp (12*c^3 + (13/4)*c^2) * (n:ℝ)^(-(6*c^2/π^2)) := by
  have hn := Nat.zero_lt_of_lt x.1.isLt
  have h := abs_le.mp (edge_main hx hc hu)
  have hp := product_pos (show 0 ≤ c/n by positivity) hu x
  rw [Real.rpow_def_of_pos (by positivity : (0:ℝ) < n),← Real.exp_add,← Real.exp_add,
    ← Real.le_log_iff_exp_le hp,← Real.log_le_iff_le_exp hp]
  constructor <;> linarith

theorem log_ratio {f : ℕ → ℝ} {a B : ℝ}
    (h : ∀ᶠ n in atTop, |f n - a*log (n:ℝ)| ≤ B) :
    Tendsto (fun n => f n / log (n:ℝ)) atTop (𝓝 a) := by
  have ht : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ?_ ((tendsto_const_nhds (x := B)).div_atTop ht)
  filter_upwards [h,ht.eventually_gt_atTop 0] with n hn hl
  rw [Real.norm_eq_abs,div_sub' hl.ne',mul_comm _ a,abs_div,abs_of_pos hl]
  exact div_le_div_of_nonneg_right hn hl.le

theorem totient_ratio :
    Tendsto (fun n => totientProfile n / log (n:ℝ)) atTop (𝓝 (6/π^2)) := by
  apply log_ratio (B := 1)
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact totient_error hn

theorem edge_exponent {c : ℝ} (hc : 0 ≤ c) (x : ∀ n, Point (n+1))
    (hx : ∀ n, (x n).1.val = 0) :
    Tendsto (fun n => log (siteProduct (x n) (c/(↑(n+1:ℕ):ℝ))) / log (↑(n+1:ℕ):ℝ))
      atTop (𝓝 (-(6*c^2/π^2))) := by
  let f : ℕ → ℝ := fun n => by
    cases n with
    | zero => exact 0
    | succ k => exact log (siteProduct (x k) (c/(↑(k+1:ℕ):ℝ)))
  have h : ∀ᶠ n in atTop, |f n - (-(6*c^2/π^2))*log (n:ℝ)| ≤ 12*c^3+(13/4)*c^2 := by
    filter_upwards [eventually_ge_atTop 1,
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (2*c)] with n hn he
    cases n with
    | zero => omega
    | succ k =>
      have hu : c/(↑(k+1:ℕ):ℝ) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      rw [neg_mul,sub_neg_eq_add]
      exact edge_main (hx k) hc hu
  exact (log_ratio h).comp (tendsto_add_atTop_nat 1)

end
end Conditioning.Square
