import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Binary prediction and change of measure, Grid Section 24. -/
namespace ResiduePath
open Finset
noncomputable section

variable {α β : Type*} [Fintype α] [Fintype β]

def avg (p f : α → ℝ) := ∑ i, p i * f i
def chi (q z : α → ℝ) := avg q (fun i => (z i - 1)^2)
def miss (x y : Bool) : ℝ := if x = y then 0 else 1
def err (p : α → ℝ) (f g : α → Bool) := avg p fun i => miss (f i) (g i)

theorem miss_mem (x y : Bool) : 0 ≤ miss x y ∧ miss x y ≤ 1 := by
  unfold miss
  split <;> norm_num

theorem triangle (p : α → ℝ) (hp : ∀ i, 0 ≤ p i) (f g h : α → Bool) :
    err p f h ≤ err p f g + err p g h := by
  unfold err avg
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hp i)
  dsimp only
  cases f i <;> cases g i <;> cases h i <;> norm_num [miss]

theorem symm (p : α → ℝ) (f g : α → Bool) : err p f g = err p g f := by
  unfold err avg
  refine sum_congr rfl fun i _ => ?_
  dsimp only
  cases f i <;> cases g i <;> simp [miss]

theorem bounds (p : α → ℝ) (hp : ∀ i, 0 ≤ p i) (unit : ∑ i, p i = 1)
    (f g : α → Bool) : 0 ≤ err p f g ∧ err p f g ≤ 1 := by
  unfold err avg
  constructor
  · exact sum_nonneg fun i _ => mul_nonneg (hp i) (miss_mem _ _).1
  · refine le_trans ?_ (le_of_eq unit)
    exact sum_le_sum fun i _ => mul_le_of_le_one_right (hp i) (miss_mem _ _).2

theorem complement (p : α → ℝ) (unit : ∑ i, p i = 1) (b : α → Bool) :
    err p b (fun _ => true) = 1 - err p b (fun _ => false) := by
  rw [eq_sub_iff_add_eq]
  unfold err avg
  rw [← sum_add_distrib, ← unit]
  refine sum_congr rfl fun i _ => ?_
  dsimp only
  cases b i <;> simp [miss]

theorem transfer (q z h : α → ℝ) (hq : ∀ i, 0 ≤ q i)
    (hh : ∀ i, 0 ≤ h i ∧ h i ≤ 1) :
    avg q (fun i => z i * h i) ≤ 2 * avg q h + chi q z ∧
    avg q h ≤ 2 * avg q (fun i => z i * h i) + chi q z := by
  have cut (i : α) : (z i - 1)^2 * h i ≤ (z i - 1)^2 :=
    mul_le_of_le_one_right (sq_nonneg _) (hh i).2
  unfold chi avg
  simp only [mul_sum, ← sum_add_distrib]
  constructor
  · refine sum_le_sum fun i _ => ?_
    have ht := mul_nonneg (sq_nonneg (z i - 3/2)) (hh i).1
    have ha : z i * h i ≤ 2*h i + (z i-1)^2 := by
      linarith only [ht, cut i, (hh i).1]
    linarith only [mul_le_mul_of_nonneg_left ha (hq i)]
  · refine sum_le_sum fun i _ => ?_
    have ha : h i ≤ 2*(z i*h i) + (z i-1)^2 := by
      linarith only [mul_nonneg (sq_nonneg (z i)) (hh i).1, cut i]
    linarith only [mul_le_mul_of_nonneg_left ha (hq i)]

def stepLaw (p : α → ℝ) (q : β → ℝ) (f g : α → Bool) (u v : β → Bool) (D : ℝ) :=
  ∀ h : Bool → Bool → ℝ, (∀ a b, 0 ≤ h a b ∧ h a b ≤ 1) →
    avg p (fun i => h (f i) (g i)) ≤ 2 * avg q (fun i => h (u i) (v i)) + D ∧
    avg q (fun i => h (u i) (v i)) ≤ 2 * avg p (fun i => h (f i) (g i)) + D

/-- A common local observation with density z under p relative to q. -/
theorem from_observation {γ : Type*} [Fintype γ]
    (p : α → ℝ) (q : β → ℝ) (w z : γ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (f g : α → Bool) (u v : β → Bool) (a b : γ → Bool)
    (P : ∀ h : Bool → Bool → ℝ, avg p (fun i => h (f i) (g i)) =
      avg w (fun i => z i * h (a i) (b i)))
    (Q : ∀ h : Bool → Bool → ℝ, avg q (fun i => h (u i) (v i)) =
      avg w (fun i => h (a i) (b i))) :
    stepLaw p q f g u v (chi w z) := by
  intro h hh
  rw [P h, Q h]
  exact transfer w z _ hw fun i => hh _ _

theorem path (q : β → ℝ) (hq : ∀ i, 0 ≤ q i) (g : ℕ → β → Bool) (n : ℕ) :
    err q (g 0) (g n) ≤ ∑ i ∈ range n, err q (g i) (g (i+1)) := by
  induction n with
  | zero => simp [err, avg, miss]
  | succ n ih =>
    rw [sum_range_succ]
    exact (triangle q hq _ (g n) _).trans (add_le_add ih le_rfl)

theorem independent (q : β → ℝ) (hq : ∀ i, 0 ≤ q i) (u v : β → Bool)
    (prod : err q u (fun _ => false) * err q v (fun _ => true) =
      avg q (fun i => miss (u i) false * miss (v i) true)) :
    err q u (fun _ => false) * err q v (fun _ => true) ≤ err q u v := by
  rw [prod]
  unfold err avg
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hq i)
  dsimp only
  cases u i <;> cases v i <;> norm_num [miss]
theorem endpoints {s a b A B K : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (left : s ≤ 2*a+A) (right : 1-s ≤ 2*b+B) (chain : a*b ≤ K) :
    s*(1-s) ≤ A+2*B+4*K := by
  linarith only [mul_le_mul_of_nonneg_right left (sub_nonneg.mpr hs'),
    mul_le_mul_of_nonneg_left right ha, mul_nonneg hs hA,
    mul_le_mul_of_nonneg_right ha' hB, chain]

/-- Equation (24.11). The laws may be on different finite spaces.
Only the endpoint product identity and the local comparisons are needed. -/
theorem binary_path (p : α → ℝ) (q : β → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ i, 0 ≤ q i) (up : ∑ i, p i = 1) (uq : ∑ i, q i = 1)
    (f : ℕ → α → Bool) (g : ℕ → β → Bool) (b : α → Bool)
    (D : ℕ → ℝ) (n : ℕ) (hd : ∀ j ≤ n, 0 ≤ D j)
    (step : ∀ j ≤ n, stepLaw p q (f j) (f (j+1)) (g j) (g (j+1)) (D j))
    (ind : err q (g 0) (fun _ => false) * err q (g (n+1)) (fun _ => true) =
      avg q (fun i => miss (g 0 i) false * miss (g (n+1) i) true)) :
    let s := err p b (fun _ => false)
    let e := fun j => err p (f j) b
    s*(1-s) ≤ e 0+D 0 + 2*(e (n+1)+D n) +
      4*∑ j ∈ range (n+1), (2*(e j+e (j+1))+D j) := by
  let zero : α → Bool := fun _ => false
  let one : α → Bool := fun _ => true
  let s := err p b zero
  have hs := bounds p hp up b zero
  have ha := bounds q hq uq (g 0) (fun _ => false)
  have hb : 1-s = err p b one := (complement p up b).symm
  have eq0 : s ≤ 2*err q (g 0) (fun _ => false) + (err p (f 0) b+D 0) := by
    have h0 : err p (f 0) zero ≤ 2*err q (g 0) (fun _ => false) + D 0 :=
      (step 0 (Nat.zero_le _) (fun x _ => miss x false) (fun x _ => miss_mem x false)).1
    have h := triangle p hp b (f 0) zero
    rw [symm p b (f 0)] at h
    dsimp [s]
    linarith
  have eq1 : 1-s ≤ 2*err q (g (n+1)) (fun _ => true) + (err p (f (n+1)) b+D n) := by
    have h1 : err p (f (n+1)) one ≤ 2*err q (g (n+1)) (fun _ => true) + D n :=
      (step n le_rfl (fun _ y => miss y true) (fun _ y => miss_mem y true)).1
    have h := triangle p hp b (f (n+1)) one
    rw [symm p b (f (n+1))] at h
    linarith only [h1, hb, h]
  refine endpoints hs.1 hs.2 ha.1 ha.2
    (add_nonneg (bounds p hp up (f 0) b).1 (hd 0 (Nat.zero_le _)))
    (add_nonneg (bounds p hp up (f (n+1)) b).1 (hd n le_rfl)) eq0 eq1 ?_
  refine ((independent q hq (g 0) (g (n+1)) ind).trans (path q hq g (n+1))).trans ?_
  refine sum_le_sum fun j hj => ?_
  have h : err q (g j) (g (j+1)) ≤ 2*err p (f j) (f (j+1)) + D j :=
    (step j (Nat.lt_succ_iff.mp (mem_range.mp hj)) miss miss_mem).2
  have h' := triangle p hp (f j) b (f (j+1))
  rw [symm p b (f (j+1))] at h'
  linarith only [h, h']
/-- The minority error is controlled by four times the cross product above
total density 1/2. Below it, charge the density deficit or the missing mass. -/
theorem minority {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    min a b ≤ 4*a*b + 2*(a+b+t-1)^2 + 2*t := by
  have hm := add_le_add (min_le_left a b) (min_le_right a b)
  by_cases h : 1/2 ≤ a+b
  · have hc : min a b ≤ 4*a*b := by
      rcases le_total a b with h1|h1
      · rw [min_eq_left h1]
        linarith only [mul_le_mul_of_nonneg_left (show 1 ≤ 4*b by linarith) ha]
      · rw [min_eq_right h1]
        linarith only [mul_le_mul_of_nonneg_left (show 1 ≤ 4*a by linarith) hb]
    linarith only [hc, sq_nonneg (a+b+t-1), ht]
  · linarith only [hm, h, sq_nonneg (a+b+t-1/2), mul_nonneg ha hb]

/-- For a test h bounded by one, transfer a squared discrepancy to a
relative bound without dividing by a possibly tiny event probability. -/
theorem local_cost {w z h : ℝ} (hw : 0 ≤ w) (hh : 0 ≤ h) (hu : h ≤ 1) :
    w*(h*(z-1))^2 ≤ w*(z-1)^2 := by
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)) hw

end
end ResiduePath
