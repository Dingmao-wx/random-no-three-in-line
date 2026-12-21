import RandomGrid.Factors

/-! The line counters equal sums of the recorded individual trials. -/
namespace RandomGrid.Scan.Params
open Finset Real
noncomputable section
open scoped Classical
variable {n : ℕ} {c : Params n} {s : State n}

theorem Reached.record_cap (hs : c.Reached s) (i : Point n) (d : Dir n) :
    s.trial i ≤ c.β ∧ s.reduced i d ≤ c.β := by
  induction hs with
  | start => exact ⟨c.beta.1,c.beta.1⟩
  | @advance s j b hs _ _ ih =>
    by_cases he : i = j
    · simpa only [next,if_pos he] using And.intro (c.probability_cap j s).2 (hs.reduced_cost j d).2
    · simpa only [next,if_neg he] using ih

theorem Reached.unseen (hs : c.Reached s) {i : Point n} (hi : i ∉ s.past) (d : Dir n) :
    s.trial i = 0 ∧ s.reduced i d = 0 := by
  induction hs with
  | start => exact ⟨rfl,rfl⟩
  | @advance s j b hs _ _ ih =>
    change i ∉ insert j s.past at hi
    rw [mem_insert,not_or] at hi
    simpa only [next,if_neg hi.1] using ih hi.2

theorem sum_record (S : Finset (Point n)) (g : Point n → ℝ)
    (i : Point n) (a : ℝ) (h : g i = 0) :
    (∑ x ∈ S, if x = i then a else g x) = (∑ x ∈ S, g x) + if i ∈ S then a else 0 := by
  have he (x : Point n) : (if x = i then a else g x) = g x + if x = i then a else 0 := by
    by_cases hh : x = i <;> simp [hh,h]
  simp_rw [he]
  rw [sum_add_distrib,sum_ite_eq']

theorem Reached.line_sums (hs : c.Reached s) (d : Dir n) (x : Point n) :
    s.P d x = ∑ j ∈ through d x, s.trial j ∧
    s.S d x = ∑ j ∈ through d x, s.reduced j d := by
  induction hs with
  | start => simp [initial]
  | @advance s i b hs hi _ ih =>
    simp only [next]
    rw [sum_record _ _ _ _ (hs.unseen hi d).1,
      sum_record _ (fun j => s.reduced j d) _ _ (hs.unseen hi d).2]
    simp only [mem_through,ih.1,ih.2,and_self]

theorem Reached.record_zero (hs : c.Reached s) {i : Point n} (hi : c.u i = 0) (d : Dir n) :
    s.trial i = 0 ∧ s.reduced i d = 0 ∧ i ∉ s.wins := by
  induction hs with
  | start => simp [initial]
  | @advance s j b hs _ hb ih =>
    by_cases he : i = j
    · subst j
      have hp : c.probability i s = 0 := if_neg (fun h => h.2.2.1.ne' hi)
      have h₀ : b = false := by cases b; rfl; exact False.elim ((hb rfl).ne' hp)
      simp [next,h₀,hp,ih.2.2]
    · cases b <;> simp [next,he,ih.1,ih.2.1,ih.2.2]

end
end RandomGrid.Scan.Params
