import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Witness and product-mixture inequalities for Theorem 1.1. -/
open Finset
namespace Conditioning.Prediction
noncomputable section

def bit (p : ℝ) (x : Bool) : ℝ := if x then p else 1-p
def link (p q : ℝ) (x y : Bool) : ℝ :=
  if x then (if y then min p q else p-min p q)
  else (if y then q-min p q else 1-max p q)

theorem link_pos {p q : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hq : q ∈ Set.Icc (0:ℝ) 1) (x y : Bool) : 0 ≤ link p q x y := by
  cases x <;> cases y <;> simp [link, hp.1, hp.2, hq.1, hq.2]

theorem first (p q : ℝ) (x : Bool) : ∑ y, link p q x y = bit p x := by
  rw [Fintype.sum_bool]
  cases x <;> simp [link, bit]
  linarith [min_add_max p q]

theorem second (p q : ℝ) (y : Bool) : ∑ x, link p q x y = bit q y := by
  rw [Fintype.sum_bool]
  cases y <;> simp [link, bit]
  linarith [min_add_max p q]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev Bits (ι : Type*) := ι → Bool
def prob (p : ι → ℝ) (x : Bits ι) : ℝ := ∏ i, bit (p i) (x i)
def joint (p q : ι → ℝ) (x y : Bits ι) : ℝ := ∏ i, link (p i) (q i) (x i) (y i)
def loss (p q : ℝ) : ℝ := (p-min p q)/p
def score (p : ι → ℝ) (a : Bits ι → ℝ) := ∑ x, prob p x * a x
def load (p : ι → ℝ) (w : Bits ι → ι → ℝ) (i : ι) := ∑ x, prob p x * w x i

def Certificate (a : Bits ι → ℝ) (w : Bits ι → ι → ℝ) : Prop :=
  (∀ x i, 0 ≤ w x i) ∧ (∀ x i, x i = false → w x i = 0) ∧
  ∀ x y, a y - a x ≤ ∑ i, w x i * (if y i then 0 else 1)

variable {p q : ι → ℝ} {a : Bits ι → ℝ} {w : Bits ι → ι → ℝ}

omit [DecidableEq ι] in
theorem prob_pos (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (x : Bits ι) : 0 ≤ prob p x := by
  apply prod_nonneg
  intro i _
  unfold bit
  split
  · exact (hp i).1
  · exact sub_nonneg.mpr (hp i).2

theorem marg_left (p q : ι → ℝ) (x : Bits ι) : ∑ y, joint p q x y = prob p x := by
  have h := Fintype.prod_sum (κ := fun _ : ι => Bool)
    (fun i z => link (p i) (q i) (x i) z)
  simp_rw [first] at h
  exact h.symm

theorem marg_right (p q : ι → ℝ) (y : Bits ι) : ∑ x, joint p q x y = prob q y := by
  have h := Fintype.prod_sum (κ := fun _ : ι => Bool)
    (fun i z => link (p i) (q i) z (y i))
  simp_rw [second] at h
  exact h.symm

theorem one_loss (p q : ι → ℝ) (x : Bits ι) (i : ι) (hi : x i = true) (hp : 0 < p i) :
    ∑ y, joint p q x y * (if y i then 0 else 1) = prob p x * loss (p i) (q i) := by
  let f (j : ι) (z : Bool) := link (p j) (q j) (x j) z *
    (if i = j then (if z then (0:ℝ) else 1) else 1)
  have aux (j : ι) : ∑ z, f j z = bit (p j) (x j) *
      (if i = j then loss (p j) (q j) else 1) := by
    by_cases h : i = j
    · subst j
      simp [f,Fintype.sum_bool,hi,link,bit,loss]
      field_simp
    · simp only [f, if_neg h, mul_one, first]
  have h := Fintype.prod_sum (κ := fun _ : ι => Bool) f
  simp_rw [aux, prod_mul_distrib, Fintype.prod_ite_eq] at h
  unfold f at h
  simp_rw [prod_mul_distrib, Fintype.prod_ite_eq] at h
  exact h.symm

theorem change (hp : ∀ i, p i ∈ Set.Ioc (0:ℝ) 1)
    (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1) (hw : Certificate a w) :
    score q a - score p a ≤ ∑ i, load p w i * loss (p i) (q i) := by
  have hp' (i : ι) : p i ∈ Set.Icc (0:ℝ) 1 := ⟨(hp i).1.le,(hp i).2⟩
  have lhs : score q a - score p a = ∑ x, ∑ y, joint p q x y * (a y - a x) := by
    simp_rw [mul_sub, sum_sub_distrib]
    rw [sum_comm (f := fun x y => joint p q x y * a y)]
    simp_rw [← sum_mul, marg_left, marg_right]
    rfl
  rw [lhs]
  calc
    _ ≤ ∑ x, ∑ y, joint p q x y * ∑ i, w x i * (if y i then 0 else 1) := by
      exact sum_le_sum fun x _ => sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (hw.2.2 x y)
          (prod_nonneg fun i _ => link_pos (hp' i) (hq i) (x i) (y i))
    _ = ∑ x, ∑ i, prob p x * w x i * loss (p i) (q i) := by
      apply sum_congr rfl
      intro x _
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      by_cases h : x i = true
      · rw [show (∑ y, joint p q x y * (w x i * (if y i then 0 else 1))) =
            w x i * ∑ y, joint p q x y * (if y i then 0 else 1) by
              rw [mul_sum]
              exact sum_congr rfl fun _ _ => mul_left_comm _ _ _, one_loss p q x i h (hp i).1]
        ring
      · simp [hw.2.1 x i (by simpa using h)]
    _ = _ := by
      rw [sum_comm]
      simp_rw [load, sum_mul]

def cost (p : ι → ℝ) (w : Bits ι → ι → ℝ) := ∑ i, (load p w i)^2 / p i
def distSq (p q : ι → ℝ) := ∑ i, (Real.sqrt (p i) - Real.sqrt (q i))^2

theorem loss_bound {u v l : ℝ} (hu : 0 < u) (hv : 0 ≤ v) (hl : 0 ≤ l) :
    l * loss u v ≤ 2 * (Real.sqrt (l^2/u) * Real.sqrt ((Real.sqrt u - Real.sqrt v)^2)) := by
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hl, Real.sqrt_sq_eq_abs]
  unfold loss
  rcases le_total u v with h | h
  · rw [min_eq_left h, sub_self, zero_div, mul_zero]
    positivity
  rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt h))]
  have aux : (u-v)/u ≤ 2*(Real.sqrt u - Real.sqrt v)/Real.sqrt u := by
    rw [div_le_div_iff₀ hu (Real.sqrt_pos.2 hu)]
    calc
      _ ≤ (2 * (Real.sqrt u - Real.sqrt v) * Real.sqrt u) * Real.sqrt u := by
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        nlinarith [Real.sq_sqrt hu.le, Real.sq_sqrt hv, sq_nonneg (Real.sqrt u - Real.sqrt v)]
      _ = _ := by rw [mul_assoc, ← sq, Real.sq_sqrt hu.le]
  refine (mul_le_mul_of_nonneg_left aux hl).trans_eq ?_
  ring

theorem near_bound (hp : ∀ i, p i ∈ Set.Ioc (0:ℝ) 1)
    (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1) (hw : Certificate a w)
    {t : ℝ} (ht : distSq p q ≤ t) :
    score q a ≤ score p a + 2 * Real.sqrt (cost p w * t) := by
  have hp' (i : ι) : p i ∈ Set.Icc (0:ℝ) 1 := ⟨(hp i).1.le,(hp i).2⟩
  have hl (i : ι) := sum_nonneg (s := univ) fun x _ =>
    mul_nonneg (prob_pos hp' x) (hw.1 x i)
  have hc (i : ι) := div_nonneg (sq_nonneg (load p w i)) (hp i).1.le
  rw [add_comm, ← sub_le_iff_le_add]
  apply (change hp hq hw).trans
  refine (sum_le_sum (s := univ) fun i _ => loss_bound (hp i).1 (hq i).1 (hl i)).trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (Real.sum_sqrt_mul_sqrt_le univ hc
    (fun i => sq_nonneg (Real.sqrt (p i) - Real.sqrt (q i)))).trans ?_
  have hD : 0 ≤ cost p w := sum_nonneg fun i _ => hc i
  change Real.sqrt (cost p w) * Real.sqrt (distSq p q) ≤ _
  rw [← Real.sqrt_mul hD]
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ht hD)

def root (p : ι → ℝ) (x : Bits ι) := ∏ i, Real.sqrt (bit (p i) (x i))

omit [DecidableEq ι] in
theorem root_pos (p : ι → ℝ) (x : Bits ι) : 0 ≤ root p x :=
  prod_nonneg fun _ _ => Real.sqrt_nonneg _

omit [DecidableEq ι] in
theorem root_sq (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (x : Bits ι) :
    (root p x)^2 = prob p x := by
  unfold root prob
  rw [← prod_pow]
  apply prod_congr rfl
  intro i _
  apply Real.sq_sqrt
  unfold bit
  split
  · exact (hp i).1
  · exact sub_nonneg.mpr (hp i).2

theorem bit_bound {u v : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    (∑ z, Real.sqrt (bit u z) * Real.sqrt (bit v z)) ≤
    Real.exp (-((Real.sqrt u - Real.sqrt v)^2)/2) := by
  apply le_trans _ (Real.add_one_le_exp _)
  simp [Fintype.sum_bool,bit]
  nlinarith [Real.sq_sqrt hu.1, Real.sq_sqrt hv.1, Real.sq_sqrt (sub_nonneg.mpr hu.2),
    Real.sq_sqrt (sub_nonneg.mpr hv.2), sq_nonneg (Real.sqrt (1-u) - Real.sqrt (1-v))]

theorem affinity (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1) :
    ∑ x, root p x * root q x ≤ Real.exp (-distSq p q / 2) := by
  have h := Fintype.prod_sum (κ := fun _ : ι => Bool)
    (fun i z => Real.sqrt (bit (p i) z) * Real.sqrt (bit (q i) z))
  simp_rw [prod_mul_distrib] at h
  unfold root
  rw [← h]
  refine (prod_le_prod (fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (fun i _ => bit_bound (hp i) (hq i))).trans_eq ?_
  rw [← Real.exp_sum]
  simp only [distSq, div_eq_mul_inv, ← sum_mul, sum_neg_distrib]

def target (p : ι → ℝ) (a : Bits ι → ℝ) (x : Bits ι) :=
  prob p x * a x / score p a

theorem min_sq {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    min (u^2) (v^2) ≤ u*v := by
  rcases le_total u v with h | h
  · exact (min_le_left _ _).trans (by rw [sq]; exact mul_le_mul_of_nonneg_left h hu)
  · exact (min_le_right _ _).trans (by rw [sq]; exact mul_le_mul_of_nonneg_right h hv)

theorem overlap_point (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1) (ha : ∀ x, a x = 0 ∨ a x = 1)
    (hs : 0 < score p a) {b : ℝ} (hb : 0 ≤ b) (x : Bits ι) :
    min (target p a x) (b * prob q x) ≤
      (Real.sqrt b / Real.sqrt (score p a)) * (root p x * root q x) := by
  have h := min_sq (div_nonneg (root_pos p x) (Real.sqrt_nonneg (score p a)))
    (mul_nonneg (Real.sqrt_nonneg b) (root_pos q x))
  rw [div_pow, mul_pow, root_sq hp, root_sq hq, Real.sq_sqrt hb, Real.sq_sqrt hs.le] at h
  refine le_trans (min_le_min ?_ le_rfl) (h.trans_eq (by ring))
  apply div_le_div_of_nonneg_right _ hs.le
  rcases ha x with h' | h' <;> simp [h', prob_pos hp x]

theorem component (hp : ∀ i, p i ∈ Set.Ioc (0:ℝ) 1)
    (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1) (ha : ∀ x, a x = 0 ∨ a x = 1)
    (hw : Certificate a w) (hs : 0 < score p a) {b : ℝ} (hb : 0 ≤ b) (t : ℝ) :
    ∑ x, min (target p a x) (b * prob q x) ≤
      b * (score p a + 2 * Real.sqrt (cost p w * t)) +
      (Real.sqrt b / Real.sqrt (score p a)) * Real.exp (-t / 2) := by
  have hp' (i : ι) : p i ∈ Set.Icc (0:ℝ) 1 := ⟨(hp i).1.le,(hp i).2⟩
  by_cases h : distSq p q ≤ t
  · refine le_add_of_le_of_nonneg (le_trans ?_ (mul_le_mul_of_nonneg_left
      (near_bound hp hq hw h) hb)) (by positivity)
    unfold score
    rw [mul_sum]
    apply sum_le_sum
    intro x _
    rcases ha x with hx | hx
    · exact (min_le_left _ _).trans (by simp [target,hx])
    · rw [hx,mul_one]
      exact min_le_right _ _
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    refine (sum_le_sum fun x _ => overlap_point hp' hq ha hs hb x).trans ?_
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (affinity hp' hq).trans
    exact Real.exp_le_exp.mpr (by linarith)

variable {J : Type*} [Fintype J]

omit [Fintype J] in
theorem min_sum (f : J → ℝ) (hf : ∀ j, 0 ≤ f j) {u : ℝ} (hu : 0 ≤ u) (s : Finset J) :
    min u (∑ j ∈ s, f j) ≤ ∑ j ∈ s, min u (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hu]
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    refine le_trans ?_ (add_le_add le_rfl ih)
    have hz : 0 ≤ ∑ j ∈ s, f j := sum_nonneg fun j _ => hf j
    rcases le_total u (f i) with h | h
    · rw [min_eq_left h]
      exact le_add_of_le_of_nonneg (min_le_left _ _) (le_min hu hz)
    rw [min_eq_right h]
    rcases le_total u (∑ j ∈ s, f j) with h' | h'
    · rw [min_eq_left h']
      exact le_add_of_nonneg_of_le (hf i) (min_le_left _ _)
    rw [min_eq_right h']
    exact min_le_right _ _

theorem weight_bound {b : J → ℝ} (hb : ∀ j, 0 ≤ b j) (htot : ∑ j, b j = 1) :
    ∑ j, Real.sqrt (b j) ≤ Real.sqrt (Fintype.card J) := by
  have h := Real.sum_sqrt_mul_sqrt_le univ hb (fun _ : J => zero_le_one (α := ℝ))
  simpa [htot] using h

def mix (b : J → ℝ) (q : J → ι → ℝ) (x : Bits ι) := ∑ j, b j * prob (q j) x
def tv {X : Type*} [Fintype X] (P Q : X → ℝ) := 1 - ∑ x, min (P x) (Q x)

theorem mixture_bound (hp : ∀ i, p i ∈ Set.Ioc (0:ℝ) 1)
    (ha : ∀ x, a x = 0 ∨ a x = 1) (hw : Certificate a w) (hs : 0 < score p a)
    {b : J → ℝ} (hb : ∀ j, 0 ≤ b j) (htot : ∑ j, b j = 1)
    {Q : J → ι → ℝ} (hq : ∀ j i, Q j i ∈ Set.Icc (0:ℝ) 1) (t : ℝ) :
    1 - score p a - 2 * Real.sqrt (cost p w * t) -
      Real.sqrt (Fintype.card J / score p a) * Real.exp (-t/2) ≤
    tv (target p a) (mix b Q) := by
  have hp' (i : ι) : p i ∈ Set.Icc (0:ℝ) 1 := ⟨(hp i).1.le,(hp i).2⟩
  have hz (x : Bits ι) : 0 ≤ target p a x := by
    have hx : 0 ≤ a x := by rcases ha x with h | h <;> simp [h]
    exact div_nonneg (mul_nonneg (prob_pos hp' x) hx) hs.le
  unfold tv mix
  rw [sub_sub, sub_sub, Real.sqrt_div (by positivity)]
  apply sub_le_sub_left
  refine (sum_le_sum fun x _ => min_sum (fun j => b j * prob (Q j) x)
    (fun j => mul_nonneg (hb j) (prob_pos (hq j) x)) (hz x) univ).trans ?_
  rw [sum_comm]
  refine (sum_le_sum fun j _ => component hp (hq j) ha hw hs (hb j) t).trans ?_
  rw [sum_add_distrib, ← sum_mul, htot, one_mul, ← sum_mul, ← add_assoc]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  simp only [div_eq_mul_inv, ← sum_mul]
  exact mul_le_mul_of_nonneg_right (weight_bound hb htot) (by positivity)

theorem prob_total (p : ι → ℝ) : ∑ x, prob p x = 1 := by
  have h := Fintype.prod_sum (κ := fun _ : ι => Bool) (fun i z => bit (p i) z)
  unfold prob
  rw [← h]
  simp [Fintype.sum_bool, bit]

theorem target_total (hs : 0 < score p a) : ∑ x, target p a x = 1 := by
  simp only [target, div_eq_mul_inv, ← sum_mul]
  exact mul_inv_cancel₀ hs.ne'

theorem mix_total {b : J → ℝ} (htot : ∑ j, b j = 1) (Q : J → ι → ℝ) :
    ∑ x, mix b Q x = 1 := by
  unfold mix
  rw [sum_comm]
  simp_rw [← mul_sum, prob_total, mul_one, htot]

theorem base_error (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (ha : ∀ x, a x = 0 ∨ a x = 1) (hs : 0 < score p a) :
    tv (target p a) (prob p) = 1 - score p a := by
  have h : score p a ≤ 1 := by
    rw [← prob_total p]
    apply sum_le_sum
    intro x _
    rcases ha x with hx | hx <;> simp [hx,prob_pos hp x]
  unfold tv
  congr 1
  apply sum_congr rfl
  intro x _
  unfold target
  rcases ha x with hx | hx
  · simp [hx,prob_pos hp x]
  · rw [hx, mul_one, min_eq_right]
    exact (le_div_iff₀ hs).mpr (mul_le_of_le_one_right (prob_pos hp x) h)

section Events
variable {X : Type*} [Fintype X] {P Q : X → ℝ}

theorem event_le (hp : ∑ x, P x = 1) (Q : X → ℝ) (s : Finset X) :
    (∑ x ∈ s, P x) - (∑ x ∈ s, Q x) ≤ tv P Q := by
  classical
  unfold tv
  rw [← hp, ← sum_sub_distrib, ← sum_sub_distrib]
  refine le_trans (sum_le_sum (s := s) (fun x _ =>
    sub_le_sub_left (min_le_right (P x) (Q x)) (P x))) ?_
  exact sum_le_sum_of_subset_of_nonneg (subset_univ s)
    (fun _ _ _ => sub_nonneg.mpr (min_le_left _ _))

theorem tv_events (hp : ∑ x, P x = 1) (hq : ∑ x, Q x = 1) :
    IsGreatest (Set.range fun s : Finset X => |(∑ x ∈ s, P x) - (∑ x ∈ s, Q x)|)
      (tv P Q) := by
  classical
  constructor
  · let s := univ.filter fun x => Q x ≤ P x
    refine ⟨s, ?_⟩
    change |(∑ x ∈ s, P x) - (∑ x ∈ s, Q x)| = _
    rw [← sum_sub_distrib, abs_of_nonneg (sum_nonneg (fun x hx =>
      sub_nonneg.mpr (mem_filter.mp hx).2))]
    unfold tv
    rw [← hp, ← sum_sub_distrib]
    unfold s
    rw [sum_filter]
    apply sum_congr rfl
    intro x _
    split
    · rename_i h
      rw [min_eq_right h]
    · rename_i h
      rw [min_eq_left (le_of_not_ge h), sub_self]
  · rintro _ ⟨s,rfl⟩
    apply abs_sub_le_iff.mpr
    refine ⟨event_le hp Q s, ?_⟩
    simpa only [tv, min_comm] using event_le hq P s
end Events

def present (x : Bits ι) (e : Finset ι) := ∀ i ∈ e, x i = true

def avoid (H : Finset (Finset ι)) (x : Bits ι) : ℝ := by
  classical
  exact if ∃ e ∈ H, present x e then 0 else 1

omit [Fintype ι] [DecidableEq ι] in
theorem binary (H : Finset (Finset ι)) (x : Bits ι) :
    avoid H x = 0 ∨ avoid H x = 1 := by
  unfold avoid
  split <;> simp

def incidence (H : Finset (Finset ι)) (r : Bits ι → Finset ι → ℝ) (x : Bits ι) (i : ι) :=
  ∑ e ∈ H, r x e * (if i ∈ e then 1 else 0)

def Selector (H : Finset (Finset ι)) (r : Bits ι → Finset ι → ℝ) : Prop :=
  (∀ x e, e ∈ H → 0 ≤ r x e) ∧ (∀ x e, e ∈ H → ¬present x e → r x e = 0) ∧
    ∀ x, ∑ e ∈ H, r x e = 1 - avoid H x

variable {H : Finset (Finset ι)} {r : Bits ι → Finset ι → ℝ}

theorem selector_certificate (hr : Selector H r) : Certificate (avoid H) (incidence H r) := by
  classical
  have hn (x : Bits ι) (i : ι) : 0 ≤ incidence H r x i := by
    exact sum_nonneg fun e he => mul_nonneg (hr.1 x e he) (by split <;> simp)
  refine ⟨hn, ?_, ?_⟩
  · intro x i hi
    apply sum_eq_zero
    intro e he
    by_cases h : i ∈ e
    · have hf : ¬present x e := by
        intro hh
        have := hh i h
        simp [hi] at this
      rw [hr.2.1 x e he hf, zero_mul]
    · simp [h]
  intro x y
  rcases binary H y with hy | hy
  · have hx : 0 ≤ avoid H x := by rcases binary H x with h | h <;> simp [h]
    rw [hy,zero_sub]
    exact le_trans (neg_nonpos.mpr hx) (sum_nonneg fun i _ =>
      mul_nonneg (hn x i) (by split <;> simp))
  rw [hy, ← hr.2.2 x]
  simp_rw [incidence, sum_mul]
  rw [sum_comm]
  apply sum_le_sum
  intro e he
  have h : ¬present y e := by
    intro h'
    have h0 : avoid H y = 0 := if_pos ⟨e,he,h'⟩
    exact zero_ne_one (h0.symm.trans hy)
  unfold present at h
  push_neg at h
  obtain ⟨i,hi,hy'⟩ := h
  apply le_trans _ (single_le_sum (f := fun j =>
    r x e * (if j ∈ e then 1 else 0) * (if y j then 0 else 1))
    (fun j _ => mul_nonneg (mul_nonneg (hr.1 x e he) (by split <;> simp))
      (by split <;> simp)) (mem_univ i))
  simp [hi,hy']

theorem hypergraph_bound (hp : ∀ i, p i ∈ Set.Ioc (0:ℝ) 1)
    (hr : Selector H r) (hs : 0 < score p (avoid H))
    {b : J → ℝ} (hb : ∀ j, 0 ≤ b j) (htot : ∑ j, b j = 1)
    {Q : J → ι → ℝ} (hq : ∀ j i, Q j i ∈ Set.Icc (0:ℝ) 1) (t : ℝ) :
    1 - score p (avoid H) - 2 * Real.sqrt (cost p (incidence H r) * t) -
      Real.sqrt (Fintype.card J / score p (avoid H)) * Real.exp (-t/2) ≤
    tv (target p (avoid H)) (mix b Q) :=
  mixture_bound hp (binary H) (selector_certificate hr) hs hb htot hq t

omit [Fintype ι] [DecidableEq ι] in
theorem selector_exists (H : Finset (Finset ι)) : ∃ r, Selector H r := by
  classical
  let r : Bits ι → Finset ι → ℝ := fun x e =>
    if h : ∃ f ∈ H, present x f then (if e = h.choose then 1 else 0) else 0
  refine ⟨r, ?_, ?_, ?_⟩
  · intro x e _
    unfold r
    split
    · split <;> simp
    · simp
  · intro x e _ he
    unfold r
    split
    · rename_i h
      exact if_neg (fun heq : e = h.choose => he (heq.symm ▸ h.choose_spec.2))
    · rfl
  intro x
  by_cases h : ∃ f ∈ H, present x f
  · simp [r,h,avoid,h.choose_spec.1]
  · simp [r,h,avoid]

def errors (K : ℕ) (p : ι → ℝ) (H : Finset (Finset ι)) : Set ℝ :=
  {z | ∃ (b : Fin K → ℝ) (Q : Fin K → ι → ℝ), (∀ j, 0 ≤ b j) ∧ (∑ j, b j = 1) ∧
    (∀ j i, Q j i ∈ Set.Icc (0:ℝ) 1) ∧ z = tv (target p (avoid H)) (mix b Q)}

/-- Both inequalities in the finite product part of Theorem 1.1. -/
theorem optimal_error {K : ℕ} (hK : 0 < K) (hp : ∀ i, p i ∈ Set.Ioc (0:ℝ) 1)
    (hr : Selector H r) (hs : 0 < score p (avoid H)) (t : ℝ) :
    1 - score p (avoid H) - 2 * Real.sqrt (cost p (incidence H r) * t) -
      Real.sqrt (K / score p (avoid H)) * Real.exp (-t/2) ≤ sInf (errors K p H) ∧
    sInf (errors K p H) ≤ 1 - score p (avoid H) := by
  have hp' (i : ι) : p i ∈ Set.Icc (0:ℝ) 1 := ⟨(hp i).1.le,(hp i).2⟩
  have hbase : 1 - score p (avoid H) ∈ errors K p H := by
    let b : Fin K → ℝ := fun j => if j = ⟨0,hK⟩ then 1 else 0
    have hb : ∑ j, b j = 1 := by simp [b]
    have he : mix b (fun _ => p) = prob p := by
      funext x
      unfold mix
      rw [← sum_mul,hb,one_mul]
    refine ⟨b,fun _ => p,?_,hb,fun _ => hp',?_⟩
    · intro j
      unfold b
      split <;> simp
    · rw [he, base_error hp' (binary H) hs]
  have hl : ∀ z ∈ errors K p H, 1 - score p (avoid H) -
      2 * Real.sqrt (cost p (incidence H r) * t) -
      Real.sqrt (K / score p (avoid H)) * Real.exp (-t/2) ≤ z := by
    rintro _ ⟨b,Q,hb,htot,hq,rfl⟩
    simpa only [Fintype.card_fin] using hypergraph_bound hp hr hs hb htot hq t
  exact ⟨le_csInf ⟨_,hbase⟩ hl,csInf_le ⟨_,hl⟩ hbase⟩

theorem tail_bound {u v δ s : ℝ} (hu : 0 < u) (hd : 0 < δ) (hv : δ ≤ v) (hs : 0 < s) :
    Real.sqrt (u/v) * Real.exp (-(Real.log u + 2/s)/2) ≤ s / Real.sqrt δ := by
  have he : Real.sqrt u = Real.exp (Real.log u / 2) := by
    rw [← Real.sqrt_sq (Real.exp_pos _).le, sq, ← Real.exp_add, add_halves, Real.exp_log hu]
  have ht : Real.exp (-(1/s)) ≤ s := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1/s)) hs.le)
    rw [mul_add, mul_one_div_cancel hs.ne', mul_one]
    linarith
  rw [Real.sqrt_div hu.le, he, div_mul_eq_mul_div, ← Real.exp_add,
    show Real.log u / 2 + -(Real.log u + 2/s)/2 = -(1/s) by ring]
  exact (div_le_div_of_nonneg_right ht (Real.sqrt_nonneg v)).trans
    (div_le_div_of_nonneg_left hs.le (Real.sqrt_pos.mpr hd) (Real.sqrt_le_sqrt hv))

theorem small_gain {K : ℕ} (hK : 0 < K) (hp : ∀ i, p i ∈ Set.Ioc (0:ℝ) 1)
    (hr : Selector H r) {δ s : ℝ} (hd : 0 < δ) (ha : δ ≤ score p (avoid H)) (hs : 0 < s)
    (hc : cost p (incidence H r) * (1 + Real.log K) ≤ s^2 / (1 + 2/s)) :
    |1 - score p (avoid H) - sInf (errors K p H)| ≤ (2 + 1/Real.sqrt δ) * s := by
  have hk : (1:ℝ) ≤ K := by exact_mod_cast hK
  have ht := tail_bound (zero_lt_one.trans_le hk) hd ha hs
  have hn : 0 ≤ cost p (incidence H r) :=
    sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hp i).1.le
  have hsq : cost p (incidence H r) * (Real.log K + 2/s) ≤ s^2 := by
    apply le_trans _ ((le_div_iff₀ (by positivity : (0:ℝ) < 1 + 2/s)).mp hc)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hn
    nlinarith [mul_nonneg (Real.log_nonneg hk) (by positivity : (0:ℝ) ≤ 2/s)]
  have hh := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq hs.le] at hh
  obtain ⟨hl,hu⟩ := optimal_error hK hp hr (hd.trans_le ha) (Real.log K + 2/s)
  rw [abs_of_nonneg (sub_nonneg.mpr hu), add_mul, one_div_mul_eq_div]
  linarith

open Filter in
/-- The product conclusion for varying finite site sets, edges and label counts. -/
theorem optimal_limit {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (p : ∀ n, V n → ℝ) (H : ∀ n, Finset (Finset (V n)))
    (r : ∀ n, Bits (V n) → Finset (V n) → ℝ) (K : ℕ → ℕ)
    (hK : ∀ n, 0 < K n) (hp : ∀ n i, p n i ∈ Set.Ioc (0:ℝ) 1)
    (hr : ∀ n, Selector (H n) (r n)) {δ : ℝ} (hd : 0 < δ)
    (ha : ∀ᶠ n in atTop, δ ≤ score (p n) (avoid (H n)))
    (hc : Tendsto (fun n => cost (p n) (incidence (H n) (r n)) * (1 + Real.log (K n)))
      atTop (nhds 0)) :
    Tendsto (fun n => 1 - score (p n) (avoid (H n)) - sInf (errors (K n) (p n) (H n)))
      atTop (nhds 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  let s := ε / 2 / (2 + 1/Real.sqrt δ)
  have hs : 0 < s := by unfold s; positivity
  have hh : (2 + 1/Real.sqrt δ) * s < ε := by
    unfold s
    rw [mul_div_cancel₀ _ (by positivity : (2:ℝ) + 1/Real.sqrt δ ≠ 0)]
    linarith
  filter_upwards [ha, Metric.tendsto_nhds.mp hc (s^2 / (1 + 2/s)) (by positivity)] with n hn h
  rw [Real.dist_eq, sub_zero] at h ⊢
  exact (small_gain (hK n) (hp n) (hr n) hd hn hs
    ((le_abs_self _).trans h.le)).trans_lt hh

end
end Conditioning.Prediction
