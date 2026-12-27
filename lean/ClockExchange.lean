import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Controlling the error seen through a recorded history.
Directed moves have a reverse, and only moves changing the record
can contribute to the error of the divergence term. -/
namespace Conditioning.Clocks
open Finset
noncomputable section
open scoped Classical

variable {Ω E H : Type*} [Fintype Ω] [Fintype E]

def drift (src : E → Ω) (rev : Equiv.Perm E) (w : E → ℝ) (u : Ω) :=
  ∑ e, if src e = u then w e - w (rev e) else 0

theorem drift_test (src : E → Ω) (rev : Equiv.Perm E)
    (w : E → ℝ) (f : Ω → ℝ) (hr : Function.Involutive rev) :
    ∑ u, f u * drift src rev w u =
      ∑ e, w e * (f (src e) - f (src (rev e))) := by
  simp only [drift,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  simp only [sum_ite_eq,mem_univ,ite_true,mul_sub,sum_sub_distrib]
  congr 1
  · exact sum_congr rfl fun e _ => mul_comm _ _
  · refine Fintype.sum_equiv rev _ _ (fun e => ?_)
    rw [hr e,mul_comm]

def changed (src : E → Ω) (rev : Equiv.Perm E) (w : E → ℝ)
    (record : Ω → H) (e : E) :=
  if record (src e) = record (src (rev e)) then 0 else w e

theorem drift_bound (src : E → Ω) (rev : Equiv.Perm E)
    (w : E → ℝ) (record : Ω → H)
    (hr : Function.Involutive rev) (hw : ∀ e, 0 ≤ w e)
    (g : H → ℝ) (hg : ∀ a, |g a| ≤ 1) :
    |∑ u, g (record u) * drift src rev w u| ≤
       2 * ∑ e, changed src rev w record e := by
  rw [drift_test src rev w (fun u => g (record u)) hr,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
  unfold changed
  split
  · rename_i h; simp [h]
  · rw [abs_mul,abs_of_nonneg (hw e),mul_comm (2:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (hw e)
    exact (abs_sub _ _).trans (by linarith [hg (record (src e)),hg (record (src (rev e)))])

theorem visible_test (src : E → Ω) (rev : Equiv.Perm E)
    (w : E → ℝ) (record : Ω → H)
    (hr : Function.Involutive rev) (hw : ∀ e, 0 ≤ w e)
    (actual residual : Ω → ℝ) (prediction : ℝ)
    (hd : ∀ u, actual u - prediction = drift src rev w u + residual u)
    (g : H → ℝ) (hg : ∀ a, |g a| ≤ 1) :
    |∑ u, g (record u) * (actual u - prediction)| ≤
       2 * (∑ e, changed src rev w record e) + ∑ u, |residual u| := by
  simp_rw [hd,mul_add,sum_add_distrib]
  apply (abs_add_le _ _).trans
  refine add_le_add (drift_bound src rev w record hr hw g hg) ?_
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hg _)

def onRecord (record : Ω → H) (f : Ω → ℝ) (a : H) :=
  ∑ u, if record u = a then f u else 0

theorem visible_error [Fintype H] (src : E → Ω) (rev : Equiv.Perm E)
    (w : E → ℝ) (record : Ω → H)
    (hr : Function.Involutive rev) (hw : ∀ e, 0 ≤ w e)
    (actual residual : Ω → ℝ) (prediction : ℝ)
    (hd : ∀ u, actual u - prediction = drift src rev w u + residual u) :
    ∑ a, |onRecord record (fun u => actual u - prediction) a| ≤
       2 * (∑ e, changed src rev w record e) + ∑ u, |residual u| := by
  let t := onRecord record (fun u => actual u - prediction)
  let g := fun a => if 0 ≤ t a then (1:ℝ) else -1
  have hg (a : H) : |g a| ≤ 1 := by dsimp [g]; split <;> simp
  have he (a : H) : |t a| = g a * t a := by
    unfold g
    split
    · rename_i h; rw [abs_of_nonneg h,one_mul]
    · rename_i h; rw [abs_of_neg (lt_of_not_ge h),neg_one_mul]
  change ∑ a, |t a| ≤ _
  simp_rw [he]
  unfold t onRecord
  simp only [mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  simp only [sum_ite_eq,mem_univ,ite_true]
  rw [← mul_sum]
  exact (le_abs_self _).trans (visible_test src rev w record hr hw actual residual prediction hd g hg)

/- The contribution from a coordinate in a legal transversal is
the number of replacements times its weight, less their weight sum. -/
def lineWeight (M k l : ℝ) := (l-1)/(M+k*l)

variable {ι : Type*}
def occupancy (s : Finset ι) (l : ι → ℝ) (K : ℝ) :=
  K + ∑ a ∈ s, (l a - 1)

def rowDrift (s : Finset ι) (l f : ι → ℝ) (M K T : ℝ) (a : ι) :=
  (M-K-(∑ b ∈ s, l b)+l a)*f a -
  (T-(∑ b ∈ s, l b*f b)+l a*f a)

theorem block_drift (s : Finset ι) (l : ι → ℝ) {M : ℝ}
    (hM : 0 < M) (hl : ∀ a ∈ s, 1 ≤ l a) (K T : ℝ) :
    let k := (s.card : ℝ)
    let f := fun a => lineWeight M k (l a)
    occupancy s l K - (K+k*T) =
      (∑ a ∈ s, rowDrift s l f M K T a) +
      (occupancy s l K+k) * ∑ a ∈ s, f a := by
  intro k f
  have hw (a : ι) (ha : a ∈ s) : l a - 1 = M*f a + k*(l a*f a) := by
    have h : 0 < M+k*l a := by
      have hk : 0 ≤ k := Nat.cast_nonneg _
      have ht : 0 ≤ l a := by linarith [hl a ha]
      positivity
    unfold f lineWeight
    field_simp
    ring
  have ha := sum_congr (s₁ := s) rfl hw
  rw [sum_add_distrib,← mul_sum,← mul_sum] at ha
  have hr (a : ι) : rowDrift s l f M K T a =
      (M-K-(∑ b ∈ s, l b))*f a + ((∑ b ∈ s, l b*f b)-T) := by
    unfold rowDrift; ring
  simp_rw [hr]
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  have hc : occupancy s l K + k = K + ∑ a ∈ s, l a := by
    rw [occupancy,sum_sub_distrib,sum_const,nsmul_eq_mul]
    unfold k; ring
  rw [hc, occupancy,ha]
  unfold k; ring

theorem block_record [Fintype H] (src : E → Ω) (rev : Equiv.Perm E)
    (w : E → ℝ) (record : Ω → H)
    (hr : Function.Involutive rev) (hw : ∀ e, 0 ≤ w e)
    (occ : Ω → Finset ι) (l : ι → ℝ) {M : ℝ} (hM : 0 < M)
    (hl : ∀ a, 1 ≤ l a) (K T : ℝ) (k : ℕ)
    (hk : ∀ u, (occ u).card = k)
    (hd : ∀ u, drift src rev w u =
      ∑ a ∈ occ u, rowDrift (occ u) l (fun b => lineWeight M k (l b)) M K T a) :
    ∑ a, |onRecord record (fun u => occupancy (occ u) l K - (K+k*T)) a| ≤
       2 * (∑ e, changed src rev w record e) +
       ∑ u, |(occupancy (occ u) l K + k) * ∑ a ∈ occ u, lineWeight M k (l a)| := by
  apply visible_error src rev w record hr hw (fun u => occupancy (occ u) l K)
    (fun u => (occupancy (occ u) l K + k) * ∑ a ∈ occ u, lineWeight M k (l a)) (K+k*T)
  intro u
  rw [hd]
  simpa only [hk] using block_drift (occ u) l hM (fun a _ => hl a) K T

def truncation (a : ℝ) (r : ℕ) := ∑ j ∈ range (r+1), (-a)^j

theorem clock_remainder (a : ℝ) (ha : 0 ≤ a) (r : ℕ) :
    1/(1+a) - truncation a r = (-a)^(r+1)/(1+a) := by
  have h : truncation a r * (1+a) = 1-(-a)^(r+1) := by
    induction r with
    | zero => simp [truncation]
    | succ r ih =>
      have h' : truncation a (r+1) = truncation a r + (-a)^(r+1) := by
        rw [truncation,sum_range_succ,truncation]
      rw [h',add_mul,ih,pow_succ (-a) (r+1)]
      ring
  rw [sub_eq_iff_eq_add,div_eq_iff (by positivity : 1+a ≠ 0),add_mul,
      div_mul_cancel₀ _ (by positivity : 1+a ≠ 0),h]
  ring

end
end Conditioning.Clocks
