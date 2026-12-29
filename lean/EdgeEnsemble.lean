import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Test functions, finite differences and score identities for Section 9. -/
namespace EdgeEnsemble
open Finset
noncomputable section

def diff (k : ℕ) (f : ℕ → ℝ) (m : ℕ) : ℝ := f (m+k) - f m

theorem telescope (f : ℕ → ℝ) (m k : ℕ) :
    diff k f m = ∑ i ∈ range k, diff 1 f (m+i) := by
  induction k with
  | zero => simp [diff]
  | succ k ih =>
    rw [sum_range_succ, ← ih]
    simp only [diff, Nat.add_succ]
    ring

theorem double_sum (f : ℕ → ℝ) (m k : ℕ) :
    diff k (diff k f) m =
    ∑ i ∈ range k, ∑ j ∈ range k, diff 1 (diff 1 f) (m+i+j) := by
  rw [telescope]
  apply sum_congr rfl
  intro i _
  rw [← telescope]
  simp only [diff, show m+i+1+k = m+i+k+1 by omega]
  ring

theorem bounded_sum (f : ℕ → ℝ) (k : ℕ) (b : ℝ)
    (h : ∀ i < k, |f i| ≤ b) :
    |∑ i ∈ range k, f i| ≤ (k:ℝ)*b := by
  calc
    _ ≤ ∑ i ∈ range k, |f i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ range k, b := sum_le_sum fun i hi => h i (mem_range.mp hi)
    _ = _ := by simp

theorem shift (f : ℕ → ℝ) (m j : ℕ) (b : ℝ)
    (h : ∀ i < j, |diff 1 f (m+i)| ≤ b) :
    |f (m+j) - f m| ≤ (j:ℝ)*b := by
  change |diff j f m| ≤ _
  rw [telescope]
  exact bounded_sum (fun i => diff 1 f (m+i)) j b h

/-- Uniform third differences control the error in a coarse second difference.
    The expression is multiplied through by k squared. -/
theorem second_step (f : ℕ → ℝ) (m k : ℕ) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ i < 2*k, |diff 1 (diff 1 (diff 1 f)) (m+i)| ≤ b) :
    |diff k (diff k f) m - (k:ℝ)^2 * diff 1 (diff 1 f) m| ≤ 2*(k:ℝ)^3*b := by
  let g := diff 1 (diff 1 f)
  have ht (i : ℕ) (hi : i < k) (j : ℕ) (hj : j < k) :
      |g (m+i+j) - g m| ≤ 2*(k:ℝ)*b := by
    rw [Nat.add_assoc]
    apply (shift g m (i+j) b (fun l _ => h l (by omega))).trans
    apply mul_le_mul_of_nonneg_right _ hb
    exact_mod_cast (show i+j ≤ 2*k by omega)
  have hs := bounded_sum
    (fun i => ∑ j ∈ range k, (g (m+i+j)-g m)) k ((k:ℝ)*(2*k*b))
    (fun i hi => bounded_sum (fun j => g (m+i+j)-g m) k _ (ht i hi))
  simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at hs
  rw [double_sum, sq, mul_assoc, show 2*(k:ℝ)^3*b = k*(k*(2*k*b)) by ring]
  exact hs

theorem perturb_second (f g : ℕ → ℝ) (m k : ℕ) (e : ℝ)
    (h0 : |f m-g m| ≤ e) (h1 : |f (m+k)-g (m+k)| ≤ e)
    (h2 : |f (m+k+k)-g (m+k+k)| ≤ e) :
    |diff k (diff k f) m - diff k (diff k g) m| ≤ 4*e := by
  simp only [diff]
  rw [abs_le] at *
  constructor <;> linarith

theorem falling_moment {ι : Type*} (s : Finset ι) (p u : ι → ℝ)
    (θ v : ℝ) (hp : ∑ i ∈ s, p i = 1)
    (hmean : ∑ i ∈ s, p i * u i = θ)
    (hvar : ∑ i ∈ s, p i * (u i - θ)^2 = v) :
    ∑ i ∈ s, p i * (u i * (u i-1)) = v + θ^2 - θ := by
  have eq : ∑ i ∈ s, p i * (u i * (u i-1)) =
      ∑ i ∈ s, (p i * (u i-θ)^2 + (2*θ-1)*(p i*u i) - θ^2*p i) := by
    exact sum_congr rfl fun i _ => by ring
  rw [eq, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hvar, hmean, hp]
  ring

theorem count_score {A c : ℝ} (hc : 0 < c) (ha : A*c^2 = 1)
    (j M : ℝ) :
    c/2 * (2*A*c)^2 * ((j-M)^2-M) = 2/c*((j-M)^2-M) := by
  have h : A = 1/c^2 := (eq_div_iff (by positivity)).mpr ha
  rw [h]
  field_simp
  ring

theorem conditional_normalization {P Q : ℝ} (hp : 0 < P) (hq : 0 < Q) (p q : ℝ) :
    p/P-q/Q = ((p-q)-(P-Q)*(q/Q))/P := by
  field_simp
  ring

theorem centred_score (θ c b j M Z U V K : ℝ) :
    θ*(b*(j-M)+Z)+c/2*((b*(j-M)+Z)^2+U+K) -
      (θ*(b*(j-M))+c/2*((b*(j-M))^2+j*V+K)) =
    (θ+c*b*(j-M))*Z+c/2*(Z^2-j*V+U) := by ring

theorem slope_constant {z c : ℝ} (hz : z ≤ 5/3) (hl : 6/5 ≤ c) (hu : c ≤ 129/100) :
    z+c^3*(z-c/(2+c)) ≤ 9/2 := by
  have hc : 0 < c := by linarith
  have h : 3/8 ≤ c/(2+c) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hb : z-c/(2+c) ≤ 5/3-3/8 := by linarith
  linarith only [hz, mul_le_mul_of_nonneg_left hb (pow_nonneg hc.le 3),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le hu 3)
      (by norm_num : (0:ℝ) ≤ 5/3-3/8)]

theorem mean_sign {m z γ : ℝ} (hm : 0 < m) (hz : z-1 ≤ 9/16) (hg : 9/16 < γ) :
    m*(-1-γ+z) < 0 := mul_neg_of_pos_of_neg hm (by linarith)

/-- A coordinate that never changes the test makes the entire signed sum vanish. -/
theorem cube_cancel {α : Type*} [DecidableEq α] (s : Finset α)
    (x : α) (hx : x ∉ s) (f : Finset α → ℝ)
    (h : ∀ t ⊆ s, f (insert x t) = f t) :
    ∑ t ∈ (insert x s).powerset, (-1:ℝ)^t.card * f t = 0 := by
  have hnot (t : Finset α) (ht : t ∈ s.powerset) : x ∉ t :=
    fun hm => hx (mem_powerset.mp ht hm)
  have hd : Disjoint s.powerset (s.powerset.image (insert x)) := by
    rw [disjoint_left]
    intro t ht hi
    obtain ⟨u, _, rfl⟩ := mem_image.mp hi
    exact hnot _ ht (mem_insert_self _ _)
  have hi : Set.InjOn (insert x) (s.powerset : Set (Finset α)) := by
    intro t ht u hu he
    have he' := congrArg (fun a : Finset α => a.erase x) he
    simpa only [erase_insert (hnot t ht), erase_insert (hnot u hu)] using he'
  rw [powerset_insert, sum_union hd, sum_image hi, ← sum_add_distrib]
  apply sum_eq_zero
  intro t ht
  rw [card_insert_of_not_mem (hnot t ht), h t (mem_powerset.mp ht), pow_succ]
  ring

/-- Recover a fine second difference from approximation on a coarse mesh. -/
theorem recover_second (f g : ℕ → ℝ) (m k : ℕ) (b e : ℝ)
    (hb : 0 ≤ b)
    (hf : ∀ i < 2*k, |diff 1 (diff 1 (diff 1 f)) (m+i)| ≤ b)
    (hg : ∀ i < 2*k, |diff 1 (diff 1 (diff 1 g)) (m+i)| ≤ b)
    (h0 : |f m-g m| ≤ e) (h1 : |f (m+k)-g (m+k)| ≤ e)
    (h2 : |f (m+k+k)-g (m+k+k)| ≤ e) :
    |(k:ℝ)^2*(diff 1 (diff 1 f) m - diff 1 (diff 1 g) m)| ≤ 4*e + 4*k^3*b := by
  have h := abs_le.mp (perturb_second f g m k e h0 h1 h2)
  have F := abs_le.mp (second_step f m k b hb hf)
  have G := abs_le.mp (second_step g m k b hb hg)
  rw [abs_le]
  constructor <;> linarith only [h,F,G]

end
end EdgeEnsemble
