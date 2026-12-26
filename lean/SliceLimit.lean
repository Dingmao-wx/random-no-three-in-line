import SliceBracket
import CountVariation

/-! Convergence of capped statistics transfers the full discrete law. -/
namespace Conditioning.Slices
open Finset Decouple
noncomputable section
variable {α : Type*} [DecidableEq α] {v : Finset α} {f : Finset α → ℝ}
  {j m : ℕ} {p : ℝ}

open Filter Topology Conditioning.Factorial

structure Bracket {β : ℕ → Type*} (V : ∀ i, Finset (β i)) (M : ℕ → ℕ)
    (lo hi δ : ℕ → ℝ) : Prop where
  valid : ∀ᶠ i in atTop, 0 < M i ∧ M i ≤ (V i).card ∧ 0 < δ i ∧
    lo i ∈ Set.Icc (0:ℝ) 1 ∧ hi i ∈ Set.Icc (0:ℝ) 1 ∧
    (V i).card*lo i + δ i ≤ M i ∧ (M i:ℝ)+δ i ≤ (V i).card*hi i
  left : Tendsto (fun i => (V i).card*lo i / M i) atTop (𝓝 1)
  right : Tendsto (fun i => (V i).card*hi i / M i) atTop (𝓝 1)
  left_err : Tendsto (fun i => penalty (M i) (δ i) ((V i).card*lo i)) atTop (𝓝 0)
  right_err : Tendsto (fun i => penalty (M i) (δ i) ((V i).card*hi i)) atTop (𝓝 0)

variable {β : ℕ → Type*} [∀ i, DecidableEq (β i)] {V : ∀ i, Finset (β i)}
  {M : ℕ → ℕ} {lo hi δ : ℕ → ℝ}

theorem Bracket.squeeze (h : Bracket V M lo hi δ) {F : ∀ i, Finset (β i) → ℝ}
    (hf : ∀ i, Deletion (F i)) {a : ℝ}
    (hl : Tendsto (fun i => avg (lo i) (V i) (F i)) atTop (𝓝 a))
    (hr : Tendsto (fun i => avg (hi i) (V i) (F i)) atTop (𝓝 a)) :
    Tendsto (fun i => slice (V i) (M i) (F i)) atTop (𝓝 a) := by
  have ht := (hl.add h.left_err).div h.left one_ne_zero
  have hb := (hr.sub h.right_err).div h.right one_ne_zero
  rw [add_zero,div_one] at ht
  rw [sub_zero,div_one] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hb ht ?_ ?_
  · filter_upwards [h.valid,h.right.eventually_const_lt zero_lt_one] with i hi' hp
    obtain ⟨hm,_,hd,_,hu,_,hs⟩ := hi'
    apply (div_le_iff₀ hp).mpr
    rw [← mul_div_assoc]
    have ha := (hf i).lower hm hu.1 hu.2 hd hs
    rw [div_mul_eq_mul_div] at ha
    linarith
  · filter_upwards [h.valid,h.left.eventually_const_lt zero_lt_one] with i hi' hp
    obtain ⟨_,hm,hd,hu,_,hs,_⟩ := hi'
    apply (le_div_iff₀ hp).mpr
    rw [← mul_div_assoc,← div_mul_eq_mul_div]
    exact (hf i).upper hm hu.1 hu.2 hd hs

def uniformMass (v : Finset α) (m : ℕ) (X : Finset α → ℕ) :=
  mass (v.powersetCard m) (fun _ => 1/(v.card.choose m:ℝ)) X

omit [DecidableEq α] in
theorem uniform_total (hm : m ≤ v.card) (X : Finset α → ℕ) :
    HasSum (uniformMass v m X) 1 := by
  have h := mass_total (v.powersetCard m) (fun _ => 1/(v.card.choose m:ℝ)) X
  have hne : (v.card.choose m:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hm).ne'
  rw [sum_const,nsmul_eq_mul,card_powersetCard,← mul_div_assoc,mul_one,div_self hne] at h
  exact h

omit [DecidableEq α] in
theorem uniform_moment (v : Finset α) (m : ℕ) (f : Finset α → ℝ) :
    slice v m f = ∑ s ∈ v.powersetCard m, 1/(v.card.choose m:ℝ) * f s := by
  rw [slice,← mul_sum]
  ring

def capAvg {γ : Type*} (S : Finset γ) (w : γ → ℝ) (X : γ → ℕ) (k : ℕ) :=
  ∑ s ∈ S, w s * (min (X s) k:ℕ)

def capLaw (g : ℕ → ℝ) (k : ℕ) :=
  (k:ℝ) - ∑ i ∈ range k, g i * ((k:ℝ)-i)

theorem cap_formula {γ : Type*} (S : Finset γ) (w : γ → ℝ) (X : γ → ℕ)
    (ht : ∑ s ∈ S, w s = 1) (k : ℕ) :
    capAvg S w X k = capLaw (mass S w X) k := by
  unfold capLaw mass
  simp only [sum_filter,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  rw [show (k:ℝ) - (∑ s ∈ S, ∑ i ∈ range k, if X s = i then w s * ((k:ℝ)-i) else 0) =
    ∑ s ∈ S, (w s * k - ∑ i ∈ range k, if X s = i then w s * ((k:ℝ)-i) else 0) by
      rw [sum_sub_distrib,← sum_mul,ht,one_mul]]
  apply sum_congr rfl
  intro s _
  simp only [sum_ite_eq,mem_range]
  split
  · rename_i hh
    rw [min_eq_left hh.le]; ring
  · rename_i hh
    rw [min_eq_right (le_of_not_gt hh),sub_zero]

theorem cap_cont {P : ℕ → ℕ → ℝ} {g : ℕ → ℝ}
    (h : ∀ k, Tendsto (fun n => P n k) atTop (𝓝 (g k))) (k : ℕ) :
    Tendsto (fun n => capLaw (P n) k) atTop (𝓝 (capLaw g k)) :=
  tendsto_const_nhds.sub (tendsto_finset_sum _ fun i _ => (h i).mul_const _)

theorem recover (g : ℕ → ℝ) (k : ℕ) :
    (k+1:ℕ) - (∑ i ∈ range k, g i * (((k+1:ℕ):ℝ)-i)) - capLaw g (k+1) = g k := by
  rw [capLaw,sum_range_succ]
  push_cast
  ring

theorem cap_inverse {P : ℕ → ℕ → ℝ} {g : ℕ → ℝ}
    (h : ∀ k, Tendsto (fun n => capLaw (P n) k) atTop (𝓝 (capLaw g k))) (k : ℕ) :
    Tendsto (fun n => P n k) atTop (𝓝 (g k)) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hs := tendsto_finset_sum (range k) (fun i hi =>
      (ih i (mem_range.mp hi)).mul_const (((k+1:ℕ):ℝ)-i))
    have ht := (hs.const_sub ((k+1:ℕ):ℝ)).sub (h (k+1))
    simpa only [recover] using ht

def independentMass (v : Finset α) (p : ℝ) (X : Finset α → ℕ) :=
  mass v.powerset (bernWeight v p) X

theorem independent_cap (v : Finset α) (p : ℝ) (X : Finset α → ℕ) (k : ℕ) :
    avg p v (fun s => (min (X s) k:ℕ)) = capLaw (independentMass v p X) k := by
  have ht : ∑ s ∈ v.powerset, bernWeight v p s = 1 := by
    simpa only [avg,mul_one] using avg_const p 1 v
  exact cap_formula _ _ _ ht k

omit [DecidableEq α] in
theorem uniform_cap (hm : m ≤ v.card) (X : Finset α → ℕ) (k : ℕ) :
    slice v m (fun s => (min (X s) k:ℕ)) = capLaw (uniformMass v m X) k := by
  rw [uniform_moment]
  apply cap_formula
  have hne : (v.card.choose m:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hm).ne'
  rw [sum_const,nsmul_eq_mul,card_powersetCard,← mul_div_assoc,mul_one,div_self hne]

theorem Bracket.count_limit (h : Bracket V M lo hi δ)
    (X : ∀ i, Finset (β i) → ℕ) (hf : ∀ i k, Deletion (fun s => (min (X i s) k:ℕ)))
    {g : ℕ → ℝ}
    (hl : ∀ k, Tendsto (fun i => independentMass (V i) (lo i) (X i) k) atTop (𝓝 (g k)))
    (hr : ∀ k, Tendsto (fun i => independentMass (V i) (hi i) (X i) k) atTop (𝓝 (g k))) (k : ℕ) :
    Tendsto (fun i => uniformMass (V i) (M i) (X i) k) atTop (𝓝 (g k)) := by
  refine cap_inverse (P := fun i => uniformMass (V i) (M i) (X i)) (fun j => ?_) k
  have ht := h.squeeze (fun i => hf i j)
    ((cap_cont hl j).congr' (Eventually.of_forall fun i => (independent_cap _ _ _ _).symm))
    ((cap_cont hr j).congr' (Eventually.of_forall fun i => (independent_cap _ _ _ _).symm))
  exact ht.congr' (h.valid.mono fun i hi => uniform_cap hi.2.1 (X i) j)

theorem Bracket.count_tv (h : Bracket V M lo hi δ)
    (X : ∀ i, Finset (β i) → ℕ) (hf : ∀ i k, Deletion (fun s => (min (X i s) k:ℕ)))
    {g : ℕ → ℝ} (hg : HasSum g 1)
    (hl : ∀ k, Tendsto (fun i => independentMass (V i) (lo i) (X i) k) atTop (𝓝 (g k)))
    (hr : ∀ k, Tendsto (fun i => independentMass (V i) (hi i) (X i) k) atTop (𝓝 (g k))) :
    Tendsto (fun i => tv (uniformMass (V i) (M i) (X i)) g) atTop (𝓝 0) := by
  refine discrete_tv ?_ hg (h.count_limit X hf hl hr)
  filter_upwards [h.valid] with i hi'
  exact ⟨uniform_total hi'.2.1 _, fun k => sum_nonneg fun _ _ => by positivity⟩

theorem count_deletion (H : Finset (Finset α)) (R : Finset α) :
    Deletion (fun s => (count H R s:ℝ)) := by
  have h : (fun s => (count H R s:ℝ)) = capped H R R.card := by
    funext s
    rw [capped,min_eq_left (show count H R s ≤ R.card from card_le_card inter_subset_left)]
  rw [h]
  exact cap_deletion H R R.card

/-- Transfer isolate laws for any sequence of finite hypergraphs. Counts in R
always test isolation against the entire sample. -/
theorem Bracket.isolate_tv (h : Bracket V M lo hi δ)
    (H : ∀ i, Finset (Finset (β i))) (R : ∀ i, Finset (β i))
    {g : ℕ → ℝ} (hg : HasSum g 1)
    (hl : ∀ k, Tendsto (fun i => independentMass (V i) (lo i) (count (H i) (R i)) k)
      atTop (𝓝 (g k)))
    (hr : ∀ k, Tendsto (fun i => independentMass (V i) (hi i) (count (H i) (R i)) k)
      atTop (𝓝 (g k))) :
    Tendsto (fun i => tv (uniformMass (V i) (M i) (count (H i) (R i))) g) atTop (𝓝 0) :=
  h.count_tv (fun i => count (H i) (R i)) (fun i => cap_deletion (H i) (R i)) hg hl hr

end
end Conditioning.Slices
