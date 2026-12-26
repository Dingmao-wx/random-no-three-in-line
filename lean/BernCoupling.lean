import SiteLoss
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Finite Bernoulli averages and a coupling that resamples the coordinates in D. -/
namespace Conditioning.Decouple
open Finset Real
noncomputable section

variable {α : Type*} [DecidableEq α] {v D S T : Finset α} {x y : α} {p : ℝ}
variable {f g : Finset α → ℝ}

def avg (p : ℝ) (v : Finset α) (f : Finset α → ℝ) :=
  ∑ s ∈ v.powerset, bernWeight v p s * f s

def mix (D s t : Finset α) := (s \ D) ∪ (t ∩ D)

def joint (p : ℝ) (v D : Finset α) (f g : Finset α → ℝ) :=
  avg p v fun s => f s * avg p v fun t => g (mix D s t)

def put (x : α) (f : Finset α → ℝ) (s : Finset α) := f (insert x s)

theorem avg_insert (hx : x ∉ v) (p : ℝ) (f : Finset α → ℝ) :
    avg p (insert x v) f = (1-p)*avg p v f + p*avg p v (put x f) := by
  have h (s : Finset α) (hs : s ∈ v.powerset) : x ∉ s := fun h => hx (mem_powerset.mp hs h)
  have hd : Disjoint v.powerset (v.powerset.image (insert x)) := by
    apply disjoint_left.mpr
    intro s hs hi
    obtain ⟨t,_,rfl⟩ := mem_image.mp hi
    exact h _ hs (mem_insert_self ..)
  have hi : Set.InjOn (fun s : Finset α => insert x s) ↑v.powerset := by
    intro s hs t ht he
    simpa [h s hs,h t ht] using congrArg (fun a : Finset α => a.erase x) he
  unfold avg
  rw [powerset_insert,sum_union hd,sum_image (fun _ hs _ ht he => hi hs ht he),mul_sum,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro s hs
    have hc := card_le_card (mem_powerset.mp hs)
    rw [bernWeight,bernWeight,card_insert_of_not_mem hx,
      show v.card+1-s.card = v.card-s.card+1 by omega,pow_succ]
    ring
  · apply sum_congr rfl
    intro s hs
    rw [put,bernWeight,bernWeight,card_insert_of_not_mem hx,card_insert_of_not_mem (h s hs),
      Nat.add_sub_add_right,pow_succ]
    ring

theorem avg_const (p r : ℝ) (v : Finset α) : avg p v (fun _ => r) = r := by
  induction v using Finset.induction_on with
  | empty => simp [avg,bernWeight]
  | @insert x v hx ih =>
    rw [avg_insert hx]
    unfold put
    rw [ih]
    ring

omit [DecidableEq α] in
theorem avg_linear (p : ℝ) (v : Finset α) (a b : ℝ) (f g : Finset α → ℝ) :
    avg p v (fun s => a*f s+b*g s) = a*avg p v f + b*avg p v g := by
  unfold avg
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

omit [DecidableEq α] in
theorem avg_congr (p : ℝ) (h : ∀ s ⊆ v, f s = g s) : avg p v f = avg p v g :=
  sum_congr rfl fun s hs => by rw [h s (mem_powerset.mp hs)]

omit [DecidableEq α] in
theorem avg_mono (hp : 0 ≤ p) (hu : p ≤ 1) (h : ∀ s ⊆ v, f s ≤ g s) :
    avg p v f ≤ avg p v g := by
  have := sub_nonneg.mpr hu
  exact sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (h s (mem_powerset.mp hs))
    (by unfold bernWeight; positivity)

theorem joint_same (p : ℝ) (v : Finset α) (f g : Finset α → ℝ) :
    joint p v ∅ f g = avg p v (fun s => f s * g s) := by
  simp [joint,mix,avg_const]

theorem joint_free (p : ℝ) (v : Finset α) (f g : Finset α → ℝ) :
    joint p v v f g = avg p v f * avg p v g := by
  unfold joint
  trans avg p v fun s => f s * avg p v g
  · refine avg_congr p (fun s hs => congrArg (f s * ·) (avg_congr p ?_))
    intro t ht
    simp [mix,sdiff_eq_empty_iff_subset.mpr hs,inter_eq_left.mpr ht]
  · simp only [avg,sum_mul,mul_assoc]

theorem joint_out (hx : x ∉ v) (p : ℝ) (D : Finset α) (f g : Finset α → ℝ) :
    joint p v (insert x D) f g = joint p v D f g := by
  refine avg_congr p fun s hs => congrArg (f s * ·) (avg_congr p ?_)
  intro t ht
  apply congrArg g
  ext y
  by_cases hy : y = x
  · subst y
    simp [mix,show x ∉ s from fun h => hx (hs h),show x ∉ t from fun h => hx (ht h)]
  · simp [mix,hy]

theorem joint_share (hx : x ∉ v) (hd : x ∉ D) (p : ℝ) (f g : Finset α → ℝ) :
    joint p (insert x v) D f g =
      (1-p)*joint p v D f g + p*joint p v D (put x f) (put x g) := by
  have h (s t : Finset α) : mix D s (insert x t) = mix D s t := by
    ext y
    by_cases hy : y = x
    · subst y; simp [mix,hd]
    · simp [mix,hy]
  have h' (s t : Finset α) : mix D (insert x s) t = insert x (mix D s t) := by
    ext y
    by_cases hy : y = x
    · subst y; simp [mix,hd]
    · simp [mix,hy]
  have he (s : Finset α) : avg p (insert x v) (fun t => g (mix D s t)) =
      avg p v (fun t => g (mix D s t)) := by
    rw [avg_insert hx]
    unfold put
    simp only [h]
    ring
  unfold joint
  rw [avg_insert hx]
  unfold put
  simp only [he]
  simp only [h']

theorem joint_split (hx : x ∉ v) (hd : x ∈ D) (p : ℝ) (f g : Finset α → ℝ) :
    joint p (insert x v) D f g =
      (1-p)*((1-p)*joint p v D f g + p*joint p v D f (put x g)) +
      p*((1-p)*joint p v D (put x f) g + p*joint p v D (put x f) (put x g)) := by
  have h (s t : Finset α) : mix D s (insert x t) = insert x (mix D s t) := by
    rw [mix,insert_inter_of_mem hd,union_insert]; rfl
  have h' (s t : Finset α) : mix D (insert x s) t = mix D s t := by
    ext y
    by_cases hy : y = x
    · subst y; simp [mix,hd]
    · simp [mix,hy]
  have he (s : Finset α) : avg p (insert x v) (fun t => g (mix D s t)) =
      (1-p)*avg p v (fun t => g (mix D s t)) + p*avg p v (fun t => put x g (mix D s t)) := by
    rw [avg_insert hx]
    unfold put
    simp only [h]
  unfold joint
  rw [avg_insert hx]
  unfold put
  simp only [h',he]
  unfold put
  congr 1 <;> congr 1 <;> rw [← avg_linear] <;> apply avg_congr <;> intros <;> ring

theorem joint_sum (p : ℝ) (v D : Finset α) (f g : Finset α → ℝ) :
    joint p v D f g = ∑ s ∈ v.powerset, ∑ t ∈ v.powerset,
      (bernWeight v p s * bernWeight v p t) * (f s * g (mix D s t)) := by
  unfold joint avg
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem joint_le {f' g' : Finset α → ℝ} (hp : 0 ≤ p) (hu : p ≤ 1)
    (h : ∀ s ⊆ v, ∀ t ⊆ v, f s * g t ≤ f' s * g' t) :
    joint p v D f g ≤ joint p v D f' g' := by
  rw [joint_sum,joint_sum]
  have := sub_nonneg.mpr hu
  apply sum_le_sum
  intro s hs
  apply sum_le_sum
  intro t ht
  have hh : mix D s t ⊆ v :=
    union_subset (sdiff_subset.trans (mem_powerset.mp hs)) (inter_subset_left.trans (mem_powerset.mp ht))
  exact mul_le_mul_of_nonneg_left (h s (mem_powerset.mp hs) _ hh) (by unfold bernWeight; positivity)

theorem joint_pos (hp : 0 ≤ p) (hu : p ≤ 1) (hf : ∀ s, 0 ≤ f s) (hg : ∀ s, 0 ≤ g s) :
    0 ≤ joint p v D f g := by
  rw [joint_sum]
  have := sub_nonneg.mpr hu
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (by unfold bernWeight; positivity) (mul_nonneg (hf _) (hg _))

theorem joint_symm (p : ℝ) (v D : Finset α) (f g : Finset α → ℝ) :
    joint p v D f g = joint p v D g f := by
  induction v using Finset.induction_on generalizing f g with
  | empty => simp [joint,avg,bernWeight,mix,mul_comm]
  | @insert x v hx ih =>
    by_cases hd : x ∈ D
    · rw [joint_split hx hd,joint_split hx hd,ih f g,ih f (put x g),ih (put x f) g,ih (put x f) (put x g)]
      ring
    · rw [joint_share hx hd,joint_share hx hd,ih f g,ih (put x f) (put x g)]

theorem joint_difference (p : ℝ) (v D : Finset α) (f g : Finset α → ℝ) (x : α) :
    joint p v D (fun s => f s - put x f s) (fun s => g s - put x g s) =
    joint p v D f g - joint p v D f (put x g) - joint p v D (put x f) g +
      joint p v D (put x f) (put x g) := by
  simp only [joint_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem joint_gap (hx : x ∉ v) (hd : x ∉ D) (p : ℝ) (f g : Finset α → ℝ) :
    joint p (insert x v) D f g - joint p (insert x v) (insert x D) f g =
      p*(1-p)*joint p v D (fun s => f s - put x f s) (fun s => g s - put x g s) := by
  rw [joint_share hx hd,joint_split hx (mem_insert_self ..),joint_difference]
  simp only [joint_out hx]
  ring

end
end Conditioning.Decouple
