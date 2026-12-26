import EdgeResidues

/-! Primitive slopes for one sign of the opposite-ray count. -/
namespace Conditioning.Square
open Finset Real Filter Topology RandomGrid
noncomputable section

variable {n a b A B u h K : ℕ}

def invPrimitive (u h : ℕ) : ℝ := if u.Coprime h then (h:ℝ)⁻¹ else 0
def band (u K : ℕ) := ∑ h ∈ Ico u (K*u), invPrimitive u h
def density (u : ℕ) := (u.totient:ℝ)/u

theorem block_inverse (hu : 0 < u) (hk : 0 < K) :
    density u * ((K:ℝ)+1)⁻¹ ≤ (∑ h ∈ Ico (K*u) ((K+1)*u), invPrimitive u h) ∧
    (∑ h ∈ Ico (K*u) ((K+1)*u), invPrimitive u h) ≤ density u * (K:ℝ)⁻¹ := by
  rw [Nat.succ_mul,sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
  have he : (∑ j ∈ range u, invPrimitive u (K*u+j)) =
      ∑ j ∈ (range u).filter u.Coprime, (↑(K*u+j:ℕ):ℝ)⁻¹ := by
    rw [sum_filter]
    apply sum_congr rfl
    intro j _
    simp only [invPrimitive,add_comm (K*u) j,Nat.coprime_add_mul_right_right]
  have hf (k : ℕ) : density u * (k:ℝ)⁻¹ =
      ∑ _j ∈ (range u).filter u.Coprime, (↑(k*u:ℕ):ℝ)⁻¹ := by
    rw [sum_const,nsmul_eq_mul,← Nat.totient_eq_card_coprime,Nat.cast_mul,
      density,mul_inv_rev,div_eq_mul_inv,mul_assoc]
  rw [he,← Nat.cast_one (R := ℝ),← Nat.cast_add,hf,hf]
  constructor
  · apply sum_le_sum
    intro j hj
    have hj' := mem_range.mp (mem_filter.mp hj).1
    exact inv_anti₀ (by positivity) (by exact_mod_cast
      (show K*u+j ≤ (K+1)*u by rw [Nat.succ_mul]; omega))
  · apply sum_le_sum
    intro j _
    exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.le_add_right (K*u) j)

def harm (k : ℕ) := ∑ j ∈ Icc 1 k, (j:ℝ)⁻¹

theorem harm_step (k : ℕ) : harm (k+1) = harm k + ((k:ℝ)+1)⁻¹ := by
  have he : Icc 1 (k+1) = insert (k+1) (Icc 1 k) := by ext; simp; omega
  rw [harm,he,sum_insert (by simp),add_comm,harm,Nat.cast_add,Nat.cast_one]

theorem band_harm (hu : 0 < u) (hk : 0 < K) :
    density u * (harm K - 1) ≤ band u K ∧
    band u K ≤ density u * (harm K - (K:ℝ)⁻¹) := by
  induction K, hk using Nat.le_induction with
  | base => simp [band,harm]
  | succ k hk ih =>
    have he : band u (k+1) = band u k + ∑ h ∈ Ico (k*u) ((k+1)*u), invPrimitive u h :=
      (sum_Ico_consecutive _ (Nat.le_mul_of_pos_left u hk)
        (Nat.mul_le_mul_right u (Nat.le_succ k))).symm
    obtain ⟨h₁,h₂⟩ := block_inverse hu hk
    rw [he,harm_step,Nat.cast_add,Nat.cast_one]
    constructor <;> linarith

theorem band_error (hu : 0 < u) (hk : 0 < K) :
    |band u K - density u * log (K:ℝ)| ≤ 2 := by
  have h := abs_le.mp (Directions.harmonic_error hk)
  change -1 ≤ harm K - log (K:ℝ) ∧ harm K - log (K:ℝ) ≤ 1 at h
  have hp : 0 ≤ density u := by unfold density; positivity
  have hq : density u ≤ 1 := (div_le_one (by positivity : (0:ℝ) < u)).mpr
    (by exact_mod_cast Nat.totient_le u)
  obtain ⟨hl,hr⟩ := band_harm hu hk
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg hp (show 0 ≤ (K:ℝ)⁻¹ by positivity)]

/-- Distances to the four sides are a (left), A (right), b (down), B (up). -/
def slopeTerm (a b A B u h : ℕ) : ℝ :=
  if u.Coprime h then
    ((min (a/u) (b/h):ℕ):ℝ) * ((min (A/u) (B/h):ℕ):ℝ)
  else 0

def slopeRow (a b A B n u : ℕ) := ∑ h ∈ Ico 0 (n+1), slopeTerm a b A B u h
def slopes (a b A B n : ℕ) := ∑ u ∈ Icc 1 a, slopeRow a b A B n u

theorem term_nonneg (a b A B u h : ℕ) : 0 ≤ slopeTerm a b A B u h := by
  unfold slopeTerm
  split <;> positivity

theorem div_close (a : ℕ) (hu : 0 < u) :
    (a:ℝ)/u ≤ (↑(a/u:ℕ):ℝ) + 1 := by
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ a hu).le

theorem floor_product (a B : ℕ) (hu : 0 < u) (hh : 0 < h) :
    0 ≤ (a:ℝ)/u * (B/h:ℝ) - (↑(a/u:ℕ):ℝ) * ↑(B/h:ℕ) ∧
    (a:ℝ)/u * (B/h:ℝ) - (↑(a/u:ℕ):ℝ) * ↑(B/h:ℕ) ≤ (a:ℝ)/u + B/h := by
  have h₁ : (↑(a/u:ℕ):ℝ) ≤ (a:ℝ)/u := Nat.cast_div_le
  have h₂ : (↑(B/h:ℕ):ℝ) ≤ (B:ℝ)/h := Nat.cast_div_le
  constructor
  · exact sub_nonneg.mpr (mul_le_mul h₁ h₂ (by positivity) (by positivity))
  have h₃ := mul_le_mul_of_nonneg_right (div_close a hu) (show 0 ≤ (B:ℝ)/h by positivity)
  have h₄ := mul_le_mul_of_nonneg_left (div_close B hh) (Nat.cast_nonneg (α := ℝ) (a/u))
  linarith

theorem middle_term (hu : 0 < u) (hb : b ≤ n) (hB : B ≤ n) (hA : B ≤ A)
    (hk : K*a ≤ b) (hm : h ∈ Ico u (K*u)) :
    |slopeTerm a b A B u h - ((a:ℝ)*B/u)*invPrimitive u h| ≤ 2*n*(h:ℝ)⁻¹ := by
  obtain ⟨hl,hr⟩ := mem_Ico.mp hm
  have hh := hu.trans_le hl
  have he : a*h ≤ b*u := calc
    _ ≤ a*(K*u) := Nat.mul_le_mul_left a hr.le
    _ = K*a*u := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hk
  have ha : a/u ≤ b/h := (Nat.le_div_iff_mul_le hh).mpr (by
    apply Nat.le_of_mul_le_mul_right _ hu
    calc
      _ = (a/u*u)*h := by ring
      _ ≤ a*h := Nat.mul_le_mul_right h (Nat.div_mul_le_self a u)
      _ ≤ _ := he)
  have h₁ : B/h ≤ A/u := (Nat.le_div_iff_mul_le hu).mpr
    ((Nat.mul_le_mul_left _ hl).trans ((Nat.div_mul_le_self B h).trans hA))
  have h₂ : (a:ℝ)/u ≤ (n:ℝ)/h := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast he.trans (Nat.mul_le_mul_right _ hb)
  have h₃ : (B:ℝ)/h ≤ (n:ℝ)/h :=
    div_le_div_of_nonneg_right (by exact_mod_cast hB) (by positivity)
  unfold slopeTerm invPrimitive
  by_cases hc : u.Coprime h
  · rw [if_pos hc,if_pos hc,min_eq_left ha,min_eq_right h₁,
      show ((a:ℝ)*B/u)*(h:ℝ)⁻¹ = (a:ℝ)/u * (B/h:ℝ) by ring,
      abs_sub_comm,abs_of_nonneg (floor_product a B hu hh).1]
    refine (floor_product a B hu hh).2.trans ?_
    rw [show 2*(n:ℝ)*(h:ℝ)⁻¹ = (n:ℝ)/h + n/h by ring]
    exact add_le_add h₂ h₃
  · rw [if_neg hc,if_neg hc,mul_zero,sub_zero,abs_zero]
    positivity

theorem middle_error (hu : 0 < u) (hb : b ≤ n) (hB : B ≤ n) (hA : B ≤ A)
    (hk : K*a ≤ b) (hm : K*u ≤ n) :
    |(∑ h ∈ Ico u (K*u), slopeTerm a b A B u h) - ((a:ℝ)*B/u)*band u K| ≤
      2*n*harm n := by
  rw [band,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (fun _ hh => middle_term hu hb hB hA hk hh)).trans ?_)
  rw [← mul_sum,harm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
  intro h hh
  exact mem_Icc.mpr ⟨hu.trans_le (mem_Ico.mp hh).1,(mem_Ico.mp hh).2.le.trans hm⟩

theorem shallow_bound (hu : 0 < u) (hA : A ≤ n) (a b B : ℕ) :
    (∑ h ∈ Ico 0 u, slopeTerm a b A B u h) ≤ (a:ℝ)*n/u := by
  calc
    _ ≤ ∑ _h ∈ Ico 0 u, (a:ℝ)/u * (n/u:ℝ) := by
      apply sum_le_sum
      intro h _
      unfold slopeTerm
      split
      · apply mul_le_mul _ _ (by positivity) (by positivity)
        · exact (Nat.cast_le.mpr (min_le_left _ _)).trans Nat.cast_div_le
        · exact (Nat.cast_le.mpr ((min_le_left _ _).trans
            (Nat.div_le_div_right hA))).trans Nat.cast_div_le
      · positivity
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,Nat.Ico_zero_eq_range,card_range]
      field_simp
      ring

theorem steep_bound (hu : 0 < u) (hK : 0 < K) (hm : K*u ≤ n)
    (hk : b ≤ 2*K*a) (hB : B ≤ n) (A : ℕ) :
    (∑ h ∈ Ico (K*u) (n+1), slopeTerm a b A B u h) ≤ 4*(a:ℝ)*n/u := by
  have hp := Nat.mul_pos hK hu
  have ht := squares_bound (K*u-1) n (by omega)
  rw [Nat.sub_add_cancel hp,Nat.cast_sub hp,Nat.cast_one,sub_add_cancel,Nat.cast_mul] at ht
  rw [Nat.Ico_succ_right]
  calc
    _ ≤ ∑ h ∈ Icc (K*u) n, ((b:ℝ)*n)*(1/(h:ℝ)^2) := by
      apply sum_le_sum
      intro h hh
      unfold slopeTerm
      split
      · rw [show ((b:ℝ)*n)*(1/(h:ℝ)^2) = (b:ℝ)/h*(n/h:ℝ) by rw [div_mul_div_comm,pow_two];ring]
        apply mul_le_mul _ _ (by positivity) (by positivity)
        · exact (Nat.cast_le.mpr (min_le_right _ _)).trans Nat.cast_div_le
        · exact (Nat.cast_le.mpr ((min_le_right _ _).trans
            (Nat.div_le_div_right hB))).trans Nat.cast_div_le
      · positivity
    _ ≤ ((2*(K:ℝ)*a)*n)*(2/(K*u:ℝ)) := by
      rw [← mul_sum]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity))
        ht (by positivity) (by positivity)
    _ = _ := by field_simp; ring

theorem row_error (hu : 0 < u) (hK : 0 < K) (hm : K*u ≤ n)
    (hk : K*a ≤ b) (hk' : b ≤ 2*K*a) (hb : b ≤ n) (hA : B ≤ A) (hn : A ≤ n) :
    |slopeRow a b A B n u - ((a:ℝ)*B/u)*(density u * log (K:ℝ))| ≤
      2*n*harm n + 7*((a:ℝ)*n/u) := by
  have hlo : u ≤ K*u := Nat.le_mul_of_pos_left _ hK
  have hB := hA.trans hn
  have h₁ := shallow_bound hu hn a b B
  have h₂ := steep_bound hu hK hm hk' hB A
  rw [show 4*(a:ℝ)*n/u = 4*((a:ℝ)*n/u) by ring] at h₂
  have h₃ := middle_error hu hb hB hA hk hm
  have h₄ := mul_le_mul_of_nonneg_left (band_error hu hK) (show 0 ≤ (a:ℝ)*B/u by positivity)
  rw [← abs_of_nonneg (show 0 ≤ (a:ℝ)*B/u by positivity),← abs_mul,
    abs_of_nonneg (show 0 ≤ (a:ℝ)*B/u by positivity)] at h₄
  have h₅ : (a:ℝ)*B/u ≤ (a:ℝ)*n/u := by
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by exact_mod_cast hB) (by positivity)) (by positivity)
  have h₆ : 0 ≤ ∑ h ∈ Ico 0 u, slopeTerm a b A B u h :=
    sum_nonneg fun _ _ => term_nonneg _ _ _ _ _ _
  have h₇ : 0 ≤ ∑ h ∈ Ico (K*u) (n+1), slopeTerm a b A B u h :=
    sum_nonneg fun _ _ => term_nonneg _ _ _ _ _ _
  rw [slopeRow,← sum_Ico_consecutive _ (Nat.zero_le (K*u)) (Nat.le_succ_of_le hm),
    ← sum_Ico_consecutive _ (Nat.zero_le u) hlo]
  rw [abs_le] at h₃ h₄ ⊢
  constructor <;> linarith [show 0 ≤ (a:ℝ)*n/u by positivity]

theorem row_total (ha : 0 < a) (hK : 0 < K) (hk : K*a ≤ b) (hk' : b ≤ 2*K*a)
    (hb : b ≤ n) (hA : B ≤ A) (hn : A ≤ n) :
    |slopes a b A B n - (a:ℝ)*B*(1+totientProfile a)*log (K:ℝ)| ≤
      9*(a:ℝ)*n*harm n := by
  have hle := (Nat.le_mul_of_pos_left a hK).trans (hk.trans hb)
  have he : (∑ u ∈ Icc 1 a, phiTerm u) = 1+totientProfile a := by
    have hi : (Icc 1 a).erase 1 = Icc 2 a := by ext; simp; omega
    rw [← add_sum_erase _ _ (mem_Icc.mpr ⟨le_rfl,ha⟩),hi]
    simp [phiTerm,totientProfile]
  have ht : (a:ℝ)*B*(1+totientProfile a)*log (K:ℝ) =
      ∑ u ∈ Icc 1 a, ((a:ℝ)*B/u)*(density u * log (K:ℝ)) := by
    rw [← he,mul_sum,sum_mul]
    apply sum_congr rfl
    intro u _
    unfold phiTerm density
    ring
  rw [slopes,ht,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun u hu =>
    row_error (mem_Icc.mp hu).1 hK
      ((Nat.mul_le_mul_left _ (mem_Icc.mp hu).2).trans (hk.trans hb)) hk hk' hb hA hn)).trans ?_)
  have hs : harm a ≤ harm n := sum_le_sum_of_subset_of_nonneg
    (Icc_subset_Icc le_rfl hle) (fun _ _ _ => by positivity)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,add_tsub_cancel_right,
    div_eq_mul_inv,← mul_sum]
  change (a:ℝ)*(2*n*harm n)+7*(a*n*harm a) ≤ _
  linarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ (a:ℝ)*n by positivity)]

theorem slope_error (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ n) (hA : B ≤ A) (hn : A ≤ n) :
    |slopes a b A B n - (a:ℝ)*B*((6/π^2)*log (a:ℝ))*log (↑(b/a:ℕ):ℝ)| ≤
      11*(a:ℝ)*n*(1+log (n:ℝ)) := by
  have hk := Nat.div_pos hab ha
  have hk' : b ≤ 2*(b/a)*a := by
    have h := Nat.lt_mul_div_succ b ha
    have h' := Nat.mul_le_mul_left a (show b/a+1 ≤ 2*(b/a) by omega)
    nlinarith
  have h₁ := row_total ha hk (Nat.div_mul_le_self b a) hk' hb hA hn
  have h₂ := abs_le.mp (totient_error ha)
  have h₃ : harm n ≤ 1 + log (n:ℝ) := by
    have h := (abs_le.mp (Directions.harmonic_error ((ha.trans_le hab).trans_le hb))).2
    change harm n - log (n:ℝ) ≤ 1 at h
    linarith
  have hl : 0 ≤ log (↑(b/a:ℕ):ℝ) := log_nonneg (by exact_mod_cast hk)
  have hu : log (↑(b/a:ℕ):ℝ) ≤ log (n:ℝ) :=
    log_le_log (by positivity) (by exact_mod_cast (Nat.div_le_self b a).trans hb)
  have h₄ := mul_le_mul_of_nonneg_right
    (show 0 ≤ 1 + totientProfile a - (6/π^2)*log (a:ℝ) by linarith)
    (show 0 ≤ (a:ℝ)*B*log (↑(b/a:ℕ):ℝ) by positivity)
  have h₅ := mul_le_mul
    (show 1 + totientProfile a - (6/π^2)*log (a:ℝ) ≤ 2 by linarith)
    (show (a:ℝ)*B*log (↑(b/a:ℕ):ℝ) ≤ (a:ℝ)*n*(1+log (n:ℝ)) from
      mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast hA.trans hn) (by positivity))
        (by linarith) hl (by positivity)) (by positivity) (by norm_num)
  have h₆ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ (a:ℝ)*n by positivity)
  rw [abs_le] at h₁ ⊢
  constructor <;> linarith [show 0 ≤ (a:ℝ)*n*(1+log (n:ℝ)) from
    mul_nonneg (by positivity) (by linarith)]

end
end Conditioning.Square
