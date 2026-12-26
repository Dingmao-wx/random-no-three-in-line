import ScoreObservation

/-! Conditional total variation on a finite Bernoulli space. The event may vary
with the observed value. The comparison law is given by its event probabilities. -/
namespace Conditioning.Stein
open Finset Real Decouple
noncomputable section
open scoped Classical

theorem sum_event_sup {ι β : Type*} [DecidableEq ι] [Nonempty β] (I : Finset ι)
    (mass : ι → ℝ) (f : ι → β → ℝ) (hm : ∀ i ∈ I, 0 < mass i) {b : ℝ}
    (h : ∀ g : ι → β, (∑ i ∈ I, mass i * f i (g i)) ≤ b) :
    (∑ i ∈ I, mass i * sSup (Set.range (f i))) ≤ b := by
  induction I using Finset.induction_on generalizing b with
  | empty =>
    obtain ⟨a⟩ := ‹Nonempty β›
    exact (sum_empty).le.trans (by simpa using h (fun _ => a))
  | @insert i I hi ih =>
    have hp := hm i (mem_insert_self ..)
    let r := ∑ j ∈ I, mass j * sSup (Set.range (f j))
    have ht (a : β) : r ≤ b - mass i * f i a := by
      apply ih (fun j hj => hm j (mem_insert_of_mem hj))
      intro g
      have hx := h (fun j => if j = i then a else g j)
      rw [sum_insert hi,if_pos rfl,add_comm] at hx
      rw [le_sub_iff_add_le]
      refine le_trans (le_of_eq (congrArg (· + mass i * f i a)
        (sum_congr rfl fun j hj => ?_))) hx
      rw [if_neg (show j ≠ i by rintro rfl; contradiction)]
    rw [sum_insert hi,← le_sub_iff_add_le,mul_comm,← le_div_iff₀ hp]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨a,rfl⟩
    rw [le_div_iff₀ hp,mul_comm,le_sub_iff_add_le]
    exact (le_sub_iff_add_le'.mp (ht a))

variable {α β : Type*} [Fintype α]
  (p : ℝ) (m : Finset α → ℕ) (V : Finset α → β) (Q : Set β → ℝ)

def observed := (univ : Finset α).powerset.image m

def obsMass (k : ℕ) := avg p univ fun s => if m s = k then 1 else 0

def jointEvent (k : ℕ) (D : Set β) :=
  avg p univ fun s => if m s = k ∧ V s ∈ D then 1 else 0

def conditionalTV (k : ℕ) :=
  sSup (Set.range fun D : Set β => jointEvent p m V k D / obsMass p m k - Q D)

def averageTV := ∑ k ∈ observed m, obsMass p m k * conditionalTV p m V Q k

theorem obs_positive (hp : 0 < p) (hu : p < 1) (k : ℕ) (hk : k ∈ observed m) :
    0 < obsMass p m k := by
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hk
  have := sub_pos.mpr hu
  refine sum_pos' (fun t _ => ?_) ⟨s,hs,?_⟩
  · simp only [bernWeight]
    split <;> positivity
  · simp [bernWeight]
    exact mul_pos (pow_pos hp _) (pow_pos (sub_pos.mpr hu) _)

end
end Conditioning.Stein
