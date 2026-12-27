import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! For a common random update of finitely many marginals, only
products of changes at distinct coordinates enter the comparison. -/
namespace Conditioning.Reveal
open Finset
noncomputable section
variable {α ι β : Type*} [Fintype α] [Fintype β]

structure Law (α : Type*) [Fintype α] where
  mass : α → ℝ
  pos : ∀ a, 0 ≤ mass a
  total : ∑ a, mass a = 1

def prodTest (P : ι → Law α) : List ι → (List α → ℝ) → ℝ
  | [], f => f []
  | i::s, f => ∑ a, (P i).mass a * prodTest P s (fun u => f (a::u))

def delta (P Q : ι → Law α) (i : ι) :=
  ∑ a, |(Q i).mass a - (P i).mass a|

def cross (d : ι → ℝ) : List ι → ℝ
  | [] => 0
  | i::s => d i * (s.map d).sum + cross d s

def linear (P Q : ι → Law α) : List ι → (List α → ℝ) → ℝ
  | [], _ => 0
  | i::s, f =>
    (∑ a, ((Q i).mass a - (P i).mass a) * prodTest P s (fun u => f (a::u))) +
      ∑ a, (P i).mass a * linear P Q s (fun u => f (a::u))

theorem average_bound (P : Law α) {f : α → ℝ} {b : ℝ} (h : ∀ a, |f a| ≤ b) :
    |∑ a, P.mass a * f a| ≤ b := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ a, P.mass a * b := sum_le_sum fun a _ => by
      rw [abs_mul,abs_of_nonneg (P.pos a)]
      exact mul_le_mul_of_nonneg_left (h a) (P.pos a)
    _ = b := by rw [← sum_mul,P.total,one_mul]

theorem signed_bound (P Q : ι → Law α) (i : ι) {f : α → ℝ} {b : ℝ}
    (h : ∀ a, |f a| ≤ b) :
    |∑ a, ((Q i).mass a - (P i).mass a) * f a| ≤ delta P Q i * b := by
  rw [delta,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h a) (abs_nonneg _)

theorem test_bound (P : ι → Law α) (s : List ι) (f : List α → ℝ) (h : ∀ u, |f u| ≤ 1) :
    |prodTest P s f| ≤ 1 := by
  induction s generalizing f with
  | nil => exact h []
  | cons i s ih =>
    rw [prodTest]
    apply average_bound
    exact fun a => ih _ (fun u => h (a::u))

theorem first_bound (P Q : ι → Law α) (s : List ι) (f : List α → ℝ)
    (h : ∀ u, |f u| ≤ 1) :
    |prodTest Q s f - prodTest P s f| ≤ (s.map (delta P Q)).sum := by
  induction s generalizing f with
  | nil => simp [prodTest]
  | cons i s ih =>
    let F := fun a u => f (a::u)
    have h1 := signed_bound P Q i (fun a => test_bound Q s (F a) (fun u => h (a::u)))
    have h2 := average_bound (P i) (fun a => ih (F a) (fun u => h (a::u)))
    rw [mul_one] at h1
    rw [prodTest,prodTest,List.map_cons,List.sum_cons]
    have hh := (abs_add_le _ _).trans (add_le_add h1 h2)
    simp only [F,sub_mul,mul_sub,sum_sub_distrib] at hh
    simpa only [sub_add_sub_cancel] using hh

theorem cross_bound (P Q : ι → Law α) (s : List ι) (f : List α → ℝ)
    (h : ∀ u, |f u| ≤ 1) :
    |prodTest Q s f - prodTest P s f - linear P Q s f| ≤ cross (delta P Q) s := by
  induction s generalizing f with
  | nil => simp [prodTest,linear,cross]
  | cons i s ih =>
    let F := fun a u => f (a::u)
    have h1 := signed_bound P Q i (fun a => first_bound P Q s (F a) (fun u => h (a::u)))
    have h2 := average_bound (P i) (fun a => ih (F a) (fun u => h (a::u)))
    have hh := (abs_add_le _ _).trans (add_le_add h1 h2)
    rw [prodTest,prodTest,linear,cross]
    refine le_trans (le_of_eq ?_) hh
    congr 1
    simp only [F,sub_mul,mul_sub,sum_sub_distrib]
    ring

def Coherent (p : Law β) (P : ι → Law α) (Q : β → ι → Law α) :=
  ∀ i a, ∑ z, p.mass z * (Q z i).mass a = (P i).mass a

theorem linear_cancel (p : Law β) (P : ι → Law α) (Q : β → ι → Law α)
    (hc : Coherent p P Q) (s : List ι) (f : List α → ℝ) :
    ∑ z, p.mass z * linear P (Q z) s f = 0 := by
  induction s generalizing f with
  | nil => simp [linear]
  | cons i s ih =>
    simp only [linear,mul_add,sum_add_distrib,mul_sum]
    apply add_eq_zero_iff_eq_neg.mpr
    rw [sum_comm,sum_comm (s := (univ : Finset β)) (t := (univ : Finset α))]
    have h1 (a : α) : (∑ z, p.mass z * (((Q z i).mass a - (P i).mass a) *
        prodTest P s (fun u => f (a::u)))) = 0 := by
      simp_rw [← mul_assoc]
      rw [← sum_mul]
      simp only [mul_sub,sum_sub_distrib,hc i a,← sum_mul,p.total,one_mul,sub_self,zero_mul]
    have h2 (a : α) : (∑ z, p.mass z * ((P i).mass a *
        linear P (Q z) s (fun u => f (a::u)))) = 0 := by
      simp_rw [mul_left_comm (p.mass _) ((P i).mass a)]
      rw [← mul_sum,ih,mul_zero]
    simp only [h1,h2,sum_const_zero,neg_zero]

theorem common_update (p : Law β) (P : ι → Law α) (Q : β → ι → Law α)
    (hc : Coherent p P Q) (s : List ι) (f : List α → ℝ) (hf : ∀ u, |f u| ≤ 1) :
    |(∑ z, p.mass z * prodTest (Q z) s f) - prodTest P s f| ≤
     ∑ z, p.mass z * cross (delta P (Q z)) s := by
  have h : |∑ z, p.mass z * (prodTest (Q z) s f - prodTest P s f - linear P (Q z) s f)| ≤
      ∑ z, p.mass z * cross (delta P (Q z)) s := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
    rw [abs_mul,abs_of_nonneg (p.pos z)]
    exact mul_le_mul_of_nonneg_left (cross_bound P (Q z) s f hf) (p.pos z)
  simp only [mul_sub,sum_sub_distrib,linear_cancel p P Q hc,sub_zero,← sum_mul,p.total,one_mul] at h
  exact h

/-- A finite horizon. At step i, averaging over a child and its parent
gives the next level average. Parent states may have probability zero. -/
theorem horizon {Ω : Type*} [Fintype Ω] (n : ℕ)
    (level : ℕ → Law Ω) (branch : ℕ → Ω → Law β)
    (P : ℕ → Ω → ι → Law α) (child : ℕ → Ω → β → Ω)
    (hpush : ∀ i < n, ∀ g : Ω → ℝ,
      ∑ w, (level i).mass w * ∑ z, (branch i w).mass z * g (child i w z) =
        ∑ v, (level (i+1)).mass v * g v)
    (hc : ∀ i < n, ∀ w, Coherent (branch i w) (P i w)
      (fun z => P (i+1) (child i w z)))
    (s : List ι) (f : List α → ℝ) (hf : ∀ u, |f u| ≤ 1) :
    |(∑ w, (level n).mass w * prodTest (P n w) s f) -
     (∑ w, (level 0).mass w * prodTest (P 0 w) s f)| ≤
     ∑ i ∈ range n, ∑ w, (level i).mass w *
       ∑ z, (branch i w).mass z * cross (delta (P i w) (P (i+1) (child i w z))) s := by
  let g := fun i w => prodTest (P i w) s f
  let t := fun i => ∑ w, (level i).mass w * g i w
  change |t n - t 0| ≤ _
  rw [← sum_range_sub (f := t)]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  have hi' := mem_range.mp hi
  unfold t
  rw [← hpush i hi' (g (i+1)),← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w _ => ?_)
  rw [← mul_sub,abs_mul,abs_of_nonneg ((level i).pos w)]
  exact mul_le_mul_of_nonneg_left (common_update _ _ _ (hc i hi' w) s f hf) ((level i).pos w)

end
end Conditioning.Reveal
