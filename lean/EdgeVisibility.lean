import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Signed pair corrections in Sections 4 and 8 of the probability draft. -/
noncomputable section
namespace EdgeVisibility
open Finset

variable {ι : Type*}

/-- Double centring of a pair kernel using a finite base distribution. -/
def center (s : Finset ι) (u : ι → ℝ) (K : ι → ι → ℝ) (x y : ι) : ℝ :=
  K x y - (∑ b ∈ s, u b * K x b) - (∑ a ∈ s, u a * K a y) +
    ∑ a ∈ s, u a * ∑ b ∈ s, u b * K a b

theorem center_additive (s : Finset ι) (u : ι → ℝ) (hu : ∑ a ∈ s, u a = 1)
    (K : ι → ι → ℝ) (f g : ι → ℝ) (c : ℝ) (x y : ι) :
    center s u (fun i j => K i j + f i + g j + c) x y = center s u K x y := by
  unfold center
  simp only [mul_add, sum_add_distrib, ← sum_mul, hu, one_mul]
  ring

theorem center_row_zero (s : Finset ι) (u : ι → ℝ) (hu : ∑ a ∈ s, u a = 1)
    (K : ι → ι → ℝ) (x : ι) :
    ∑ y ∈ s, u y * center s u K x y = 0 := by
  unfold center
  simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul, hu, one_mul]
  simp_rw [mul_sum]
  rw [sum_comm (s := s) (t := s)]
  rw [sub_self, zero_sub, neg_add_eq_zero]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  ring

theorem product_marginals (a b l r t : ℝ) :
    (a+t*l)*(b+t*r) = a*b + t*(l*b+a*r) + t^2*l*r := by ring

theorem merge_identity (a b c d p : ℝ) :
    (a+(b+c+d)*(1-p)) - (a+(b+c)*(1-p)+d*(1-p)^2) = d*p*(1-p) := by ring

theorem count_recenter (k c j m : ℝ) :
    k/2*((j-m)^2-j) - c*((j-m)^2-m) + c*(j-m) =
      (k-2*c)/2*((j-m)^2-j) := by ring

theorem residue_pair (d e h : ℕ) (hh : h ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) :
    ((h:ℝ)^2 / (Nat.lcm d e : ℝ)^2) *
    ((d:ℝ)^2 / (h:ℝ)^2) * ((e:ℝ)^2 / (h:ℝ)^2) =
      (Nat.gcd d e : ℝ)^2 / (h:ℝ)^2 := by
  have hl : (Nat.lcm d e : ℝ) ≠ 0 := by exact_mod_cast Nat.lcm_ne_zero hd he
  have hh' : (h:ℝ) ≠ 0 := by exact_mod_cast hh
  have hg : (Nat.gcd d e : ℝ) * (Nat.lcm d e : ℝ) = (d:ℝ)*e := by
    exact_mod_cast Nat.gcd_mul_lcm d e
  field_simp
  linear_combination -(h:ℝ)^4 * ((Nat.gcd d e : ℝ) * (Nat.lcm d e : ℝ) + (d:ℝ)*e) * hg

theorem parity_excess :
    ((1:ℝ) - 1/2^2) / (2+1)^2 = 1/12 := by norm_num

/-- The relative contribution of a prime divisor to the mass ratio. -/
theorem prime_term (r : ℝ) (hr : 2 ≤ r) :
    3/8 ≤ (r^2-1)/(r*(r+2)) := by
  rw [le_div_iff₀ (by nlinarith : 0 < r*(r+2))]
  nlinarith [sq_nonneg (r-2)]

def ratio (w : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ h ∈ k.divisors, (h:ℝ)^2 * w h

theorem gain_away_from_one (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (ha : 8/11 < w 1)
    (hp : ∀ r : ℕ, Nat.Prime r →
      (r:ℝ)^2 * w r = w 1 * (((r:ℝ)^2-1)/(r*(r+2:ℝ))))
    (k : ℕ) (hk : k ≠ 0) (hk' : k ≠ 1) :
    1 < ratio w k := by
  obtain ⟨r, hr, hdiv⟩ := Nat.exists_prime_and_dvd hk'
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr.two_le
  have hsub : ({1,r} : Finset ℕ) ⊆ k.divisors := by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd _, hk⟩
    · exact Nat.mem_divisors.mpr ⟨hdiv, hk⟩
  unfold ratio
  apply lt_of_lt_of_le _ (sum_le_sum_of_subset_of_nonneg hsub
    (fun i _ _ => mul_nonneg (sq_nonneg (i:ℝ)) (hw i)))
  rw [sum_pair (Ne.symm hr.ne_one), hp r hr, Nat.cast_one, one_pow, one_mul]
  linarith [mul_le_mul_of_nonneg_left (prime_term r hr') (hw 1)]

theorem one_deficit_tv (f : ℕ → ℝ) (hf : HasSum f 0)
    (h1 : f 1 ≤ 0) (ho : ∀ k, k ≠ 1 → 0 ≤ f k) :
    HasSum (fun k => |f k|) (-2 * f 1) := by
  have h := hf.add (hasSum_ite_eq (1:ℕ) (-2 * f 1))
  rw [zero_add] at h
  apply h.congr_fun
  intro k
  by_cases e : k = 1
  · subst k
    rw [if_pos rfl, abs_of_nonpos h1]
    ring
  · rw [if_neg e, abs_of_nonneg (ho k e), add_zero]

/-- TV for a limiting difference given by the divisor ratio.
The existence of the law and the asymptotic passage to it are inputs. -/
theorem visibility (w base f : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (ha : 8/11 < w 1) (hb : w 1 ≤ 1)
    (hp : ∀ r : ℕ, Nat.Prime r →
      (r:ℝ)^2 * w r = w 1 * (((r:ℝ)^2-1)/(r*(r+2:ℝ))))
    (hn : ∀ k, 0 ≤ base k) (hf : HasSum f 0) (hz : f 0 = 0)
    (hratio : ∀ k, k ≠ 0 → f k = base k * (ratio w k - 1)) :
    HasSum (fun k => |f k|) (2 * base 1 * (1 - w 1)) := by
  have he : f 1 = base 1 * (w 1 - 1) := by
    rw [hratio 1 one_ne_zero]
    simp [ratio]
  have h : HasSum (fun k => |f k|) (-2 * f 1) := by
    apply one_deficit_tv f hf
    · rw [he]
      exact mul_nonpos_of_nonneg_of_nonpos (hn 1) (sub_nonpos.mpr hb)
    · intro k hk
      by_cases hk' : k = 0
      · rw [hk', hz]
      rw [hratio k hk']
      exact mul_nonneg (hn k) (sub_nonneg.mpr (gain_away_from_one w hw ha hp k hk' hk).le)
  convert h using 1
  rw [he]
  ring

end EdgeVisibility
