import RandomGrid.RedEntropy

/-! Construct the erased law by summing all paths with the same red trace. -/
namespace RandomGrid.Tagged
open Finset Real
noncomputable section
variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {k : ℕ}

theorem word_length {i : ℕ} {a : List ι} (ha : a ∈ words s i) : a.length = i := by
  induction i generalizing a with
  | zero => simp only [words,mem_singleton] at ha; simp [ha]
  | succ i ih =>
    rw [words] at ha
    obtain ⟨⟨b,x⟩,hb,rfl⟩ := mem_image.mp ha
    simp [ih (mem_product.mp hb).1]

namespace PrefixLaw
variable (L : PrefixLaw s k) (red : ι → Prop) [DecidablePred red]

def symbol (x : ι) : Option ι := if red x then some x else none

def traceMass (i : ℕ) (t : List (Option ι)) :=
  ∑ a ∈ words s i, if a.map (symbol red) = t then L.mass a else 0

theorem trace_nn (i : ℕ) (t : List (Option ι)) : 0 ≤ L.traceMass red i t := by
  apply sum_nonneg
  intro a _
  split
  · exact L.nn _
  · exact le_rfl

theorem trace_support {i : ℕ} {a : List ι} (ha : a ∈ words s i) :
    L.mass a ≤ L.traceMass red i (a.map (symbol red)) := by
  let f := fun b : List ι => if b.map (symbol red) = a.map (symbol red) then L.mass b else 0
  have hn : ∀ b ∈ words s i, 0 ≤ f b := by
    intro b _
    unfold f
    split
    · exact L.nn _
    · exact le_rfl
  simpa only [f,if_true] using single_le_sum hn ha

theorem trace_red (i : ℕ) (t : List (Option ι)) (x : ι) (hx : x ∈ s) (hr : red x) :
    L.traceMass red (i+1) (symbol red x :: t) =
      ∑ b ∈ words s i, if b.map (symbol red) = t then L.mass (x::b) else 0 := by
  unfold traceMass
  rw [word_sum]
  apply sum_congr rfl
  intro b _
  rw [sum_eq_single_of_mem x hx]
  · simp
  intro y _ hy
  have hne : symbol red y ≠ symbol red x := by
    by_cases hh : red y <;> simp [symbol,hh,hr,hy]
  simp [hne]

theorem trace_blank (i : ℕ) (t : List (Option ι)) :
    L.traceMass red (i+1) (none :: t) =
      ∑ b ∈ words s i, ∑ x ∈ s, if red x then 0 else
        if b.map (symbol red) = t then L.mass (x::b) else 0 := by
  rw [traceMass,word_sum]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro x _
  by_cases hx : red x <;> simp [symbol,hx]

theorem trace_sum {i : ℕ} (hi : i < k) (t : List (Option ι)) :
    (∑ x ∈ s, if red x then L.traceMass red (i+1) (symbol red x :: t) else 0) +
      L.traceMass red (i+1) (none :: t) = L.traceMass red i t := by
  have hh : (∑ x ∈ s, if red x then L.traceMass red (i+1) (symbol red x :: t) else 0) =
      ∑ x ∈ s, ∑ b ∈ words s i, if red x then
        (if b.map (symbol red) = t then L.mass (x::b) else 0) else 0 := by
    apply sum_congr rfl
    intro x hx
    by_cases hr : red x
    · simp only [hr,if_true,L.trace_red red i t x hx hr]
    · simp [hr]
  rw [hh, sum_comm, L.trace_blank, ← sum_add_distrib]
  apply sum_congr rfl
  intro b hb
  rw [← sum_add_distrib]
  refine Eq.trans (sum_congr (s₁ := s) (g := fun x =>
    if b.map (symbol red) = t then L.mass (x::b) else 0) rfl ?_) ?_
  · intro x _
    by_cases h : red x <;> simp [h]
  · by_cases he : b.map (symbol red) = t
    · simp [he,L.children i hi b hb]
    · simp [he]

def erased : L.Erasure red where
  mass := fun a => L.traceMass red a.length (a.map (symbol red))
  blank := fun a => L.traceMass red (a.length+1) (none :: a.map (symbol red))
  root := by simp [traceMass,words,L.root]
  nn := fun _ => L.trace_nn red _ _
  bn := fun _ => L.trace_nn red _ _
  support := by
    intro i _ a ha hp
    rw [word_length ha]
    exact hp.trans_le (L.trace_support red ha)
  erase := by
    intro i _ a _ x _ hx
    simp [symbol,hx]
  sum := by
    intro i hi a ha
    simp only [List.length_cons,List.map_cons,word_length ha]
    exact (L.trace_sum red hi _).le

theorem red_trace_bound :
    (∑ i ∈ range k, L.expect i (fun a => ∑ x ∈ s, redPart red (L.nextProb a) x)) ≤
      L.expect k (fun a => -log (L.traceMass red k (a.map (symbol red)))) := by
  refine (L.red_chain (L.erased red)).trans_eq ?_
  unfold expect
  apply sum_congr rfl
  intro a ha
  simp only [erased,word_length ha]

end PrefixLaw
end
end RandomGrid.Tagged
