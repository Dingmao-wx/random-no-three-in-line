import FixedOptimum

/-! Square-root bounds on each side of the one-step comparison. -/
namespace Conditioning.Bridges
open Finset Real Decouple Stein Slices Square RandomGrid Filter Topology
noncomputable section
open scoped Classical
variable {α : Type*} [DecidableEq α] [Fintype α] {m : ℕ} {p δ : ℝ}

omit [DecidableEq α] in
theorem rate_round (hp : 0 < p) (hu : p ≤ 1/2)
    (hm : m+1 = ⌊center α p⌋₊) :
    rate α m ≤ 2*p ∧ |rate α m / p - 1| * center α p ≤ 1 + 2*p*center α p := by
  let N := (Fintype.card α : ℝ)
  have h : (m:ℝ)+1 ≤ N*p := by
    rw [← Nat.cast_one (R := ℝ),← Nat.cast_add,hm]
    exact Nat.floor_le (by unfold center; positivity)
  have h' := Nat.lt_floor_add_one (center α p)
  rw [← hm] at h'
  push_cast at h'
  change N*p < _ at h'
  have hm' : (m:ℝ) < N := by nlinarith [show 0 ≤ N by positivity]
  have hj : m < Fintype.card α := by unfold N at hm'; exact_mod_cast hm'
  have hr : rate α m * (N-m) = m+1 := by
    rw [rate,Nat.cast_sub hj.le,div_mul_cancel₀ _ (sub_pos.mpr hm').ne']
  have hq : rate α m ≤ 2*p := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr hm')
    rw [hr]
    nlinarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) m)]
  have he : (rate α m / p - 1) * center α p = rate α m * N - N*p := by
    change _ * (N*p) = _
    field_simp
    ring
  refine ⟨hq,?_⟩
  have ht : 0 ≤ center α p := by unfold center; positivity
  rw [← abs_of_nonneg ht,← abs_mul,he,abs_of_nonneg ht]
  change |rate α m * N - N*p| ≤ 1 + 2*p*(N*p)
  have hn := rate_nn α m
  have hv := mul_le_mul hq (show (m:ℝ) ≤ N*p by linarith) (Nat.cast_nonneg _) (by positivity)
  exact abs_le.mpr ⟨by nlinarith [mul_nonneg hn (Nat.cast_nonneg (α := ℝ) m)],by linarith⟩

theorem total_ceiling (w : Score α) (hp : 0 ≤ p) (hu : p ≤ 1) :
    w.total p ≤ center α p := by
  rw [Score.total,← avg_const p (center α p) (univ : Finset α)]
  apply avg_mono hp hu
  intro s _
  rw [center,← card_univ,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum (fun x _ => mul_le_of_le_one_right hp (w.cap x _))

theorem root_charge {x t y D : ℝ} (hx : 0 ≤ x) (h : x ≤ t) (ht : 0 < t)
    (hy : 0 ≤ y) (hb : y*t ≤ D*√t) : y*x ≤ D*√x := by
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr ht)
  calc
    _ = y*√x*√x*√t := by rw [mul_assoc y (√x),Real.mul_self_sqrt hx]
    _ ≤ y*√x*√t*√t := by have := Real.sqrt_le_sqrt h; gcongr
    _ = y*t*√x := by rw [mul_assoc _ (√t),Real.mul_self_sqrt ht.le]; ring
    _ ≤ _ := by rw [mul_right_comm D]; gcongr

theorem score_scale (w : Score α) (hp : 0 < p) (hu : p ≤ 1/2)
    (hm : m+1 = ⌊center α p⌋₊) (ht : 0 < center α p)
    (hδ : 0 < δ) (h1 : δ ≤ 1)
    (he : 1+4098*p*center α p ≤ δ/2*√(center α p))
    (hv : w.spread p ≤ w.total p * (δ/4096)^2) :
    sourceCost w m p ≤ δ*√(w.total p) ∧
    targetCost w m p ≤ 20000*√(w.total p) := by
  obtain ⟨hq,hq'⟩ := rate_round hp hu hm
  have hx := total_pos w hp.le (by linarith)
  have hxt := total_ceiling w hp.le (by linarith)
  have hn := rate_nn α m
  have hr := root_charge hx hxt ht
    (show 0 ≤ |rate α m / p - 1| + 2048 * rate α m by positivity)
    (D := δ/2) (by linarith only [he,hq',mul_le_mul_of_nonneg_right hq ht.le])
  have hs : √(w.spread p) ≤ √(w.total p)*(δ/4096) := by
    refine (Real.sqrt_le_sqrt hv).trans_eq ?_
    rw [Real.sqrt_mul hx,Real.sqrt_sq (by positivity)]
  have hl := mul_le_mul ((div_le_iff₀ hp).mpr hq) hs (by positivity) (by norm_num)
  have hsrc : sourceCost w m p ≤ δ*√(w.total p) := by
    unfold sourceCost
    linarith only [hl,hr]
  refine ⟨hsrc,?_⟩
  have hf : √(w.spread p + w.total p) ≤ 2*√(w.total p) := by
    have hv' := hv.trans (mul_le_of_le_one_right hx (by nlinarith : (δ/4096)^2 ≤ 1))
    apply (Real.sqrt_le_iff).mpr
    rw [mul_pow,Real.sq_sqrt hx]
    exact ⟨by positivity, by linarith⟩
  have hh := root_charge hx hxt ht (show 0 ≤ √(center α p) / center α p by positivity)
    (D := 1) (by rw [div_mul_cancel₀ _ ht.ne',one_mul])
  rw [one_mul,div_mul_eq_mul_div,mul_comm,← div_mul_eq_mul_div] at hh
  unfold targetCost surplusCost
  linarith only [hf,hh,hsrc,mul_le_of_le_one_left (Real.sqrt_nonneg (w.total p)) h1,
    Real.sqrt_nonneg (w.total p)]

end
end Conditioning.Bridges
