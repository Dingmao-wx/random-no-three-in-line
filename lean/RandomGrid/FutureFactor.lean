import RandomGrid.Factors

/-! A future factor either follows the common multiplier, omits the
joining line, or is killed on becoming inactive. -/
namespace RandomGrid.Scan.Params
open Finset Real
noncomputable section
open scoped Classical
variable {n : ℕ} {c : Params n} {s : State n} {x i : Point n} {b : Bool}

theorem action_regular (hne : x ≠ i) {m : Mode n} (h : m ≠ .without (joinDir x i)) :
    (c.next i s b).Z x = s.Z x * c.action i s b x m := by
  by_cases hu : c.changes s i x <;> simp [next,action,updating,hu,h,hne]

theorem omit_live (hne : x ≠ i) (h : c.live (c.next i s b) x) (d : Dir n) :
    (c.next i s b).Z x / (c.next i s b).F d x =
      (s.Z x/s.F d x) * c.action i s b x (.without d) := by
  have hx := live_before h
  by_cases hd : d = joinDir x i
  · subst d
    have he := (joined x i).symm
    by_cases ho : occupied s (joinDir x i) i
    · have hb : b = false := by
        cases b
        · rfl
        · exact False.elim (no_prior h ho)
      have hu : c.changes s i x := ⟨hne,hx,ho⟩
      have hp : 0 < 1-c.probability i s := by linarith [(c.probability_small i s).2]
      have ht : update (c.probability i s) false ≠ 0 :=
        (div_pos zero_lt_one hp).ne'
      rw [hb]
      simp only [next,if_pos hu,he,ho,true_and,if_true,action,updating,ne_eq,not_true_eq_false,
        and_false,if_false,hne,false_and,mul_one,mul_div_mul_right _ _ ht]
    · have hu : ¬ c.changes s i x := fun hh => ho hh.2.2
      simp [next,action,updating,hu,ho,hne]
  · have he : key d i ≠ key d x := fun hh => hd (join_eq hne hh.symm).symm
    have hf : (c.next i s b).F d x = s.F d x := if_neg (fun hu => he hu.1)
    rw [hf,action_regular hne (m := .without d) (fun he => hd (Mode.without.inj he))]
    ring

theorem pending_step (hs : c.Reached s) (hne : x ≠ i) (m : Mode n) :
    c.pending (c.next i s b) x m ≤ c.pending s x m * c.action i s b x m := by
  have hn := mul_nonneg (hs.pending_nn x m) (c.action_nn i s b x m)
  by_cases ht : c.live (c.next i s b) x
  · have hu := live_before ht
    cases m with
    | frozen => exact (action_regular hne (m := .frozen) (by simp)).le
    | trial =>
      rw [pending,if_pos ht,pending,if_pos hu]
      exact (action_regular hne (m := .trial) (by simp)).le
    | success =>
      rw [pending,if_pos ht,pending,if_pos hu]
      exact (action_regular hne (m := .success) (by simp)).le
    | without d =>
      rw [pending,if_pos ht,pending,if_pos hu,omit_live hne ht]
  · cases m with
    | frozen => exact (action_regular hne (m := .frozen) (by simp)).le
    | _ => rw [pending,if_neg ht]; exact hn

theorem tracker_future (hs : c.Reached s) (hx : x ∉ s.past) (hne : x ≠ i) (m : Mode n) :
    c.tracker (c.next i s b) x m ≤ c.tracker s x m * c.action i s b x m := by
  have ht : x ∉ (c.next i s b).past := fun h => hx ((mem_insert.mp h).resolve_left hne)
  rw [tracker,if_neg ht,tracker,if_neg hx]
  exact pending_step hs hne m

end
end RandomGrid.Scan.Params
