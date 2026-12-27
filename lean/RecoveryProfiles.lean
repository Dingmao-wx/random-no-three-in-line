import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Finite ingredients of Prescribing recovery profiles in
vertex-transitive hypergraphs. -/
namespace RecoveryProfiles
open Finset Real
noncomputable section

variable {ι Ω : Type*} [DecidableEq ι] [Fintype Ω]

/-- Weighted double counting. The inner incidence sum is the chance
of containing a given test subset when the weights are probabilities. -/
theorem incidence (U : Finset ι) (X : Ω → Finset ι) (w : Ω → ℝ)
    (k j : ℕ) (hU : ∀ i, X i ⊆ U) (hk : ∀ i, (X i).card = k) :
    (∑ s ∈ U.powersetCard j, ∑ i, if s ⊆ X i then w i else 0) =
    (k.choose j : ℝ) * ∑ i, w i := by
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have e : (U.powersetCard j).filter (fun s => s ⊆ X i) = (X i).powersetCard j := by
    ext s
    simp only [mem_filter, mem_powersetCard]
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨h.1.trans (hU i),h.2⟩,h.1⟩⟩
  rw [← sum_filter, e, sum_const, card_powersetCard, hk i, nsmul_eq_mul]

theorem symmetric_inclusion (U : Finset ι) (X : Ω → Finset ι) (w : Ω → ℝ)
    (k j : ℕ) (hU : ∀ i, X i ⊆ U) (hk : ∀ i, (X i).card = k)
    (hw : ∑ i, w i = 1) (c : ℝ)
    (hc : ∀ s ∈ U.powersetCard j, (∑ i, if s ⊆ X i then w i else 0) = c) :
    (U.card.choose j : ℝ) * c = k.choose j := by
  have t := incidence U X w k j hU hk
  rw [sum_congr rfl hc, sum_const, card_powersetCard, nsmul_eq_mul, hw, mul_one] at t
  exact t

omit [DecidableEq ι] in
/-- Count all choices with prescribed sizes in the two sign parts. -/
theorem layer_count (U V : Finset ι) (a b : ℕ) :
    ((U.powersetCard a) ×ˢ (V.powersetCard b)).card =
       U.card.choose a * V.card.choose b := by
  rw [card_product, card_powersetCard, card_powersetCard]

theorem layer_ratio (r a : ℕ) :
    ((r+1).choose a : ℝ) * ((r:ℝ)+1-a) = ((r:ℝ)+1)*r.choose a := by
  have f : (r+1).choose a * (r+1) = (r+1)*r.choose a + (r+1).choose a * a := by
    cases a with
    | zero => simp
    | succ a =>
      have h := Nat.succ_mul_choose_eq r a
      rw [Nat.choose_succ_succ r a]
      rw [Nat.choose_succ_succ r a] at h
      rw [Nat.add_mul, Nat.add_comm (r.choose a * (r+1)), Nat.mul_comm (r.choose a),
        Nat.mul_comm (r.choose (a+1))]
      exact congrArg ((r+1)*r.choose (a+1) + ·) h
  have t := congrArg Nat.cast (α := ℕ) (β := ℝ) f
  push_cast at t
  linarith only [t]

/-- If the newly enlarged sign part has required fraction at least h,
the corresponding count grows by at least the factor exp h. -/
theorem layer_growth (r a : ℕ) (ha : a ≤ r) (h : ℝ)
    (hh : h * ((r:ℝ)+1) ≤ (a:ℝ)) :
    exp h * (r.choose a : ℝ) ≤ ((r+1).choose a : ℝ) := by
  have h₁ : 0 < (r:ℝ)+1 := by positivity
  have h₂ : 0 < (r:ℝ)+1-a := by
    have t : (a:ℝ) ≤ r := by exact_mod_cast ha
    linarith
  have v := log_le_sub_one_of_pos (div_pos h₂ h₁)
  have h₃ : ((r:ℝ)+1-a)/((r:ℝ)+1) ≤ 1-h := by
    rw [div_le_iff₀ h₁]
    linarith
  have u : log (((r:ℝ)+1-a)/((r:ℝ)+1)) ≤ -h := by linarith
  rw [log_div h₂.ne' h₁.ne'] at u
  have e : exp h ≤ ((r:ℝ)+1)/((r:ℝ)+1-a) := by
    rw [← le_log_iff_exp_le (div_pos h₁ h₂), log_div h₁.ne' h₂.ne']
    linarith
  apply le_trans (mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (r.choose a)))
  rw [div_mul_eq_mul_div, div_le_iff₀ h₂, layer_ratio]

theorem mixture_step (w u v : Ω → ℝ) (h : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hu : 0 < ∑ i, w i*u i)
    (hg : ∀ i, exp h*u i ≤ v i) :
    h + log (∑ i, w i*u i) ≤ log (∑ i, w i*v i) := by
  have t : exp h * (∑ i, w i*u i) ≤ ∑ i, w i*v i := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hg i) (hw i)
  have z := log_le_log (mul_pos (exp_pos h) hu) t
  rwa [log_mul (exp_pos h).ne' hu.ne',log_exp] at z

/-- Telescope over any interval of balanced counts. -/
theorem step_sum (f : ℕ → ℝ) (a length : ℕ) (h : ℝ)
    (hg : ∀ i < length, h+f (a+i) ≤ f (a+i+1)) :
    length*h+f a ≤ f (a+length) := by
  induction length with
  | zero => simp
  | succ l ih =>
    have t := ih fun i hi => hg i (Nat.lt_succ_of_lt hi)
    have z := hg l (Nat.lt_succ_self _)
    rw [Nat.cast_succ, ← Nat.add_assoc a l 1]
    linarith

/-- Number of consecutive counts with logarithmic mass in [-g,g]. -/
theorem band_length (f : ℕ → ℝ) (a length : ℕ) (h g : ℝ) (hh : 0 < h)
    (hg : ∀ i < length, h+f (a+i) ≤ f (a+i+1))
    (lo : -g ≤ f a) (hi : f (a+length) ≤ g) :
    (length:ℝ)+1 ≤ 1+2*g/h := by
  have t : (length:ℝ) ≤ 2*g/h := by
    rw [le_div_iff₀ hh]
    linarith only [lo,hi,step_sum f a length h hg]
  linarith

theorem band_mass (f p : ℕ → ℝ) (a length : ℕ) (h g atom : ℝ)
    (hh : 0 < h) (ha : 0 ≤ atom)
    (hg : ∀ i < length, h+f (a+i) ≤ f (a+i+1))
    (lo : -g ≤ f a) (hi : f (a+length) ≤ g)
    (hp : ∀ i ≤ length, p (a+i) ≤ atom) :
    (∑ i ∈ range (length+1), p (a+i)) ≤ (1+2*g/h)*atom := by
  calc
    _ ≤ ∑ _i ∈ range (length+1), atom :=
      sum_le_sum fun i hi => hp i (Nat.le_of_lt_succ (mem_range.mp hi))
    _ = ((length:ℝ)+1)*atom := by
      rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right (band_length f a length h g hh hg lo hi) ha

/-- Ratios of degrees to totals inherit bounds shared by every layer.
The factors u are layer masses and a are within-layer marginals. -/
theorem layer_marginal (u a : Ω → ℝ) (l r : ℝ)
    (hn : ∀ i, 0 ≤ u i) (hp : 0 < ∑ i, u i)
    (hl : ∀ i, l ≤ a i) (hr : ∀ i, a i ≤ r) :
    l ≤ (∑ i, u i*a i)/(∑ i, u i) ∧
    (∑ i, u i*a i)/(∑ i, u i) ≤ r := by
  rw [le_div_iff₀ hp, div_le_iff₀ hp, mul_comm l, mul_comm r, sum_mul,sum_mul]
  exact ⟨sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hl i) (hn i),
         sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hr i) (hn i)⟩

theorem overlap_bound (u : Ω → ℝ) (k r : ℝ) (hk : 0 < k)
    (hn : ∀ i, 0 ≤ u i) (hr : ∀ i, u i ≤ r) (hs : ∑ i, u i = k) :
    (∑ i, (u i)^2)/k ≤ r := by
  rw [div_le_iff₀ hk, ← hs, mul_sum]
  exact sum_le_sum fun i _ => by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hr i) (hn i)

/-- Algebra behind (4.3). The imbalance in the observed sample is
the sum of the planted bias and the centred fluctuation. -/
theorem own_layer (k n t s d v l : ℝ) (hn : 0 < n) (ht : 0 < t)
    (hs : s^2 = n) (hl : l*s = k) :
    k*d*(k*d+t*s*v)/(t*n) - l^2*d^2/(2*t) =
      l^2*d^2/(2*t) + l*d*v := by
  rw [← hl, ← hs]
  have h : s ≠ 0 := by
    intro he
    rw [he] at hs
    linarith
  field_simp
  ring

/-- Joint success in the equal two-centre mixture, with one component
success probability u and the other 1-u. -/
theorem two_centres (u : ℝ) :
    (u^2 + (1-u)^2)/2 = 1/4 + (u-1/2)^2 := by ring

theorem strict_excess (u : ℝ) (hu : u ≠ 1/2) :
    1/4 < (u^2 + (1-u)^2)/2 := by
  rw [two_centres]
  exact lt_add_of_pos_right _ (sq_pos_of_ne_zero (sub_ne_zero.mpr hu))

end
end RecoveryProfiles
