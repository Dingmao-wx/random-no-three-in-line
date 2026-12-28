import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two-order comparisons for finite positive arrays. -/
namespace OrderRange
open Finset
noncomputable section

variable {ι : Type*} [Fintype ι] [Nonempty ι]

def mix (x y t : ℝ) := x ^ (1-t) * y ^ t

theorem mix_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (s : ℝ) :
    0 < mix x y s :=
  mul_pos (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hy _)

theorem mix_one (x y : ℝ) : mix x y 1 = y := by simp [mix]

theorem compose {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (t s : ℝ) :
    mix x (mix x y t) s = mix x y (t*s) := by
  unfold mix
  rw [Real.mul_rpow (Real.rpow_pos_of_pos hx _).le (Real.rpow_pos_of_pos hy _).le,
    ← Real.rpow_mul hx.le, ← Real.rpow_mul hy.le, ← mul_assoc, ← Real.rpow_add hx]
  ring_nf

theorem increase {x y z s : ℝ} (hx : 0 < x) (hy : 0 < y) (hyz : y < z) (hs : 0 < s) :
    mix x y s < mix x z s :=
  mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hy.le hyz hs) (Real.rpow_pos_of_pos hx _)

theorem mono {x y X Y s : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hu : x ≤ X) (hv : y ≤ Y) (hs : 0 < s) (ht : s ≤ 1) :
    mix x y s ≤ mix X Y s :=
  mul_le_mul (Real.rpow_le_rpow hx.le hu (sub_nonneg.mpr ht))
    (Real.rpow_le_rpow hy.le hv hs.le) (Real.rpow_pos_of_pos hy _).le
    (Real.rpow_pos_of_pos (hx.trans_le hu) _).le

omit [Nonempty ι] in
theorem holder {x y : ι → ℝ} (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    {s : ℝ} (hs : 0 < s) (ht : s ≤ 1) :
    ∑ i, mix (x i) (y i) s ≤ mix (∑ i, x i) (∑ i, y i) s := by
  rcases ht.eq_or_lt with rfl|ht
  · simp [mix_one]
  have hp : 0 < 1-s := sub_pos.mpr ht
  have hc : Real.HolderConjugate (1-s)⁻¹ s⁻¹ := by
    rw [Real.holderConjugate_iff, inv_inv, inv_inv]
    exact ⟨(one_lt_inv₀ hp).mpr (by linarith), by ring⟩
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg univ hc
    (f := fun i => (x i) ^ (1-s)) (g := fun i => (y i) ^ s)
    (fun i _ => (Real.rpow_pos_of_pos (hx i) _).le)
    (fun i _ => (Real.rpow_pos_of_pos (hy i) _).le)
  have ex (i : ι) : (x i ^ (1-s)) ^ (1-s)⁻¹ = x i := by
    rw [← Real.rpow_mul (hx i).le, mul_inv_cancel₀ hp.ne', Real.rpow_one]
  have ey (i : ι) : (y i ^ s) ^ s⁻¹ = y i := by
    rw [← Real.rpow_mul (hy i).le, mul_inv_cancel₀ hs.ne', Real.rpow_one]
  simp_rw [ex, ey, one_div, inv_inv] at h
  exact h

theorem spos {x : ι → ℝ} (hx : ∀ i, 0 < x i) : 0 < ∑ i, x i :=
  sum_pos (fun i _ => hx i) univ_nonempty

def curve (a T : ι → ℝ) (b q t : ℝ) :=
  ∑ i, a i * T i ^ (b + t * (q-b) - 1)

theorem curve_pos {a T : ι → ℝ} (ha : ∀ i, 0 < a i) (hT : ∀ i, 0 < T i)
    (b q t : ℝ) : 0 < curve a T b q t :=
  spos fun i => mul_pos (ha i) (Real.rpow_pos_of_pos (hT i) _)

omit [Nonempty ι] in
theorem interpolate {a T : ι → ℝ} (ha : ∀ i, 0 < a i) (hT : ∀ i, 0 < T i)
    (b q t : ℝ) {s : ℝ} (hs : 0 < s) (ht : s ≤ 1) :
    curve a T b q (t*s) ≤ mix (curve a T b q 0) (curve a T b q t) s := by
  let f := fun u i => a i * T i ^ (b + u * (q-b) - 1)
  have hf (u : ℝ) (i : ι) : 0 < f u i := mul_pos (ha i) (Real.rpow_pos_of_pos (hT i) _)
  refine le_trans ?_ (holder (hf 0) (hf t) hs ht)
  unfold curve
  apply le_of_eq
  refine sum_congr rfl fun i _ => ?_
  dsimp [f,mix]
  rw [Real.mul_rpow (ha i).le (Real.rpow_pos_of_pos (hT i) _).le,
    Real.mul_rpow (ha i).le (Real.rpow_pos_of_pos (hT i) _).le,
    ← Real.rpow_mul (hT i).le, ← Real.rpow_mul (hT i).le, mul_mul_mul_comm,
    ← Real.rpow_add (ha i), ← Real.rpow_add (hT i), sub_add_cancel, Real.rpow_one]
  ring_nf
variable {a T z : ι → ℝ} {b q t l Q : ℝ}

theorem extend_up (ha : ∀ i, 0 < a i) (hT : ∀ i, 0 < T i)
    (hQ : 0 < Q) (hl : 0 < l) (hlt : l ≤ t)
    (base : curve a T b q t ≤ mix (curve a T b q 0) Q t) :
    curve a T b q l ≤ mix (curve a T b q 0) Q l := by
  have ht := hl.trans_le hlt
  have hs := div_pos hl ht
  have hs1 := (div_le_one ht).mpr hlt
  have h0 := curve_pos ha hT b q 0
  have h := (interpolate ha hT b q t hs hs1).trans
    (mono h0 (curve_pos ha hT b q t) le_rfl base hs hs1)
  rwa [compose h0 hQ, mul_div_cancel₀ _ ht.ne'] at h

theorem extend_down (ha : ∀ i, 0 < a i) (hT : ∀ i, 0 < T i)
    (hQ : 0 < Q) (ht : 0 < t) (htl : t ≤ l)
    (base : mix (curve a T b q 0) Q t ≤ curve a T b q t) :
    mix (curve a T b q 0) Q l ≤ curve a T b q l := by
  have hl := ht.trans_le htl
  have hs := div_pos ht hl
  have hs1 := (div_le_one hl).mpr htl
  have h0 := curve_pos ha hT b q 0
  by_contra! hbad
  have h := (interpolate ha hT b q l hs hs1).trans_lt
    (increase h0 (curve_pos ha hT b q l) hbad hs)
  rw [compose h0 hQ, mul_div_cancel₀ _ hl.ne'] at h
  exact (not_lt_of_ge base) h

theorem left_boundary (ha : ∀ i, 0 < a i) (hT : ∀ i, 0 < T i)
    (hQ : 0 < Q) (hl : 0 < l) (hl1 : l ≤ 1) (opt : curve a T b q 1 ≤ Q) :
    curve a T b q l ≤ mix (curve a T b q 0) Q l :=
  extend_up ha hT hQ hl hl1 (by rwa [mix_one])

theorem right_boundary (ha : ∀ i, 0 < a i) (hT : ∀ i, 0 < T i)
    (hQ : 0 < Q) (hl1 : 1 ≤ l) (opt : Q ≤ curve a T b q 1) :
    mix (curve a T b q 0) Q l ≤ curve a T b q l :=
  extend_down ha hT hQ zero_lt_one hl1 (by rwa [mix_one])

def obj (a z : ι → ℝ) (q : ℝ) := ∑ i, a i ^ q * z i ^ (1-q)

theorem obj_pos (ha : ∀ i, 0 < a i) (hz : ∀ i, 0 < z i) (q : ℝ) :
    0 < obj a z q :=
  spos fun i => mul_pos (Real.rpow_pos_of_pos (ha i) _) (Real.rpow_pos_of_pos (hz i) _)

/-- The cancellation behind the divergence identity before normalisation. -/
theorem cancel {A D Z : ℝ} (ha : 0 < A) (hd : 0 < D) (hz : 0 < Z)
    (b : ℝ) (hq : 0 < q) :
    mix (Z * D ^ b) (A * D ^ (b + 1/q * (q-b) - 1)) q = A ^ q * Z ^ (1-q) := by
  unfold mix
  rw [Real.mul_rpow hz.le (Real.rpow_pos_of_pos hd _).le,
    Real.mul_rpow ha.le (Real.rpow_pos_of_pos hd _).le,
    ← Real.rpow_mul hd.le, ← Real.rpow_mul hd.le, mul_mul_mul_comm, ← Real.rpow_add hd,
    show b*(1-q)+(b+1/q*(q-b)-1)*q = 0 by field_simp; ring]
  simp [mul_comm]

theorem above (ha : ∀ i, 0 < a i) (hT : ∀ i, 0 < T i) (hz : ∀ i, 0 < z i)
    (hq : 1 < q) (hl : 0 < l) (hr : l ≤ 1/q)
    (price : ∑ i, z i * T i ^ b ≤ curve a T b q 0) :
    curve a T b q l ≤ mix (curve a T b q 0) (obj a z q) l := by
  have hq0 : 0 < q := by linarith
  have hs := one_div_pos.mpr hq0
  have ht := (div_le_one hq0).mpr hq.le
  have hv (i : ι) := mul_pos (hz i) (Real.rpow_pos_of_pos (hT i) b)
  have hw (i : ι) := mul_pos (Real.rpow_pos_of_pos (ha i) q) (Real.rpow_pos_of_pos (hz i) (1-q))
  refine extend_up ha hT (obj_pos ha hz q) hl hr ?_
  refine le_trans ?_ ((holder hv hw hs ht).trans
    (mono (spos hv) (spos hw) price le_rfl hs ht))
  apply le_of_eq
  unfold curve
  refine sum_congr rfl fun i _ => ?_
  rw [← cancel (ha i) (hT i) (hz i) b hq0,
    compose (hv i) (mul_pos (ha i) (Real.rpow_pos_of_pos (hT i) _)),
    mul_div_cancel₀ _ hq0.ne', mix_one]

theorem below (ha : ∀ i, 0 < a i) (hT : ∀ i, 0 < T i) (hz : ∀ i, 0 < z i)
    (hq : 0 < q) (hq1 : q < 1) (hr : 1/q ≤ l)
    (price : ∑ i, z i * T i ^ b ≤ curve a T b q 0) :
    mix (curve a T b q 0) (obj a z q) l ≤ curve a T b q l := by
  have hv (i : ι) := mul_pos (hz i) (Real.rpow_pos_of_pos (hT i) b)
  have hw (i : ι) := mul_pos (ha i) (Real.rpow_pos_of_pos (hT i) (b+1/q*(q-b)-1))
  have h0 := curve_pos ha hT b q 0
  have aux : obj a z q ≤ mix (curve a T b q 0) (curve a T b q (1/q)) q := by
    refine le_trans ?_ ((holder hv hw hq hq1.le).trans
      (mono (spos hv) (spos hw) price le_rfl hq hq1.le))
    apply le_of_eq
    exact sum_congr rfl fun i _ => (cancel (ha i) (hT i) (hz i) b hq).symm
  refine extend_down ha hT (obj_pos ha hz q) (one_div_pos.mpr hq) hr ?_
  by_contra! hbad
  have h := increase h0 (curve_pos ha hT b q (1/q)) hbad hq
  rw [compose h0 (obj_pos ha hz q), one_div_mul_cancel hq.ne', mix_one] at h
  exact (not_lt_of_ge aux) h
/- Any finite nonnegative row prices with this cost and these edge
scores give the price hypothesis of both comparisons. -/
omit [Nonempty ι] in
theorem price_bound {κ : Type*} [Fintype κ] (inc : κ → ι → ℝ) (y cap : κ → ℝ)
    (hy : ∀ j, 0 ≤ y j)
    (scores : ∀ i, T i ^ b = ∑ j, y j * inc j i)
    (feas : ∀ j, ∑ i, z i * inc j i ≤ cap j)
    (cost : ∑ j, y j * cap j = curve a T b q 0) :
    ∑ i, z i * T i ^ b ≤ curve a T b q 0 := by
  simp_rw [scores, mul_sum]
  rw [sum_comm, ← cost]
  refine sum_le_sum fun j _ => ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (feas j) (hy j))
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by ring

def load (p e : ℝ) (j : ℕ) :=
  p ^ j * (j+2 : ℝ) * (1+j*e) / 2

theorem row_formula (p e : ℝ) (j : ℕ) :
    p ^ j * (((j:ℝ)+2)*(j+1)/2*e + (j+2)*(1-e)/2) = load p e j := by
  unfold load
  ring

theorem row_step {p e : ℝ} (hp : 0 ≤ p) (he : 0 ≤ e) (j : ℕ) :
    load p e (j+1) ≤ load p e j * (3*p*(1+e)/2) := by
  unfold load
  push_cast
  rw [pow_succ]
  have h : 0 ≤ p^j*p*(j+j*e+3*(j:ℝ)^2*e^2+6*j*e^2+(j:ℝ)^2*e) := by positivity
  linarith only [h]

theorem row_capacity {p e : ℝ} (hp : 0 ≤ p) (he : 0 ≤ e)
    (small : 3*p*(1+e) ≤ 2) (j : ℕ) : load p e j ≤ 1 := by
  induction j with
  | zero => norm_num [load]
  | succ j ih =>
    refine (row_step hp he j).trans ?_
    exact (mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ 3*p*(1+e)/2)).trans
      (by linarith)

theorem half_rows {e : ℝ} (he : 0 ≤ e) (h : e ≤ 1/3) (j : ℕ) :
    load (1/2) e j ≤ 1 := row_capacity (by norm_num) he (by linarith) j

theorem quarter_rows {e : ℝ} (he : 0 ≤ e) (h : e ≤ 1) (j : ℕ) :
    load (1/4) e j ≤ 1 := row_capacity (by norm_num) he (by linarith) j

end
end OrderRange
