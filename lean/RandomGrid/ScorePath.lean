import RandomGrid.FairHit

/-! A pathwise decomposition of the successful trials' log loss. -/
namespace RandomGrid.Scan.Params
open Finset Real
noncomputable section
open scoped Classical
variable {n : ℕ} {c : Params n} {s : State n}

def logLoss (c : Params n) (s : State n) (i : Point n) :=
  hit s i*(-log (c.u i)-log (s.Z i))

theorem Reached.loss_sum (hs : c.Reached s) :
    (∑ x, c.logLoss s x) = s.score := by
  induction hs with
  | start => simp [initial,logLoss,hit]
  | @advance s i b h hi hb ih =>
    have he : (∑ x ∈ univ.erase i, c.logLoss (c.next i s b) x) =
        ∑ x ∈ univ.erase i, c.logLoss s x := by
      apply sum_congr rfl
      intro x hx
      have hn := (mem_erase.mp hx).1
      by_cases hw : x ∈ s.wins
      · have hc : ¬c.changes s i x := fun ht => ht.2.1.1 (h.wins_past hw)
        cases b <;> simp [logLoss,next,hit,hn,hw,hc]
      · cases b <;> simp [logLoss,next,hit,hn,hw]
    have hz : c.logLoss s i = 0 := by rw [logLoss,h.fresh_hit hi,zero_mul]
    rw [← sum_erase_add _ _ (mem_univ i),hz,add_zero] at ih
    rw [← sum_erase_add _ _ (mem_univ i),he,ih]
    cases b
    · simp [logLoss,next,hit,show i ∉ s.wins from fun hw => hi (h.wins_past hw)]
    · have hl := (c.probability_pos i s).mp (hb rfl)
      have hc : ¬c.changes s i i := fun ht => ht.1 rfl
      simp only [logLoss,hit,next,if_true,mem_insert_self,if_neg hc,one_mul]
      rw [show c.probability i s = c.u i*s.Z i from if_pos hl,
        log_mul hl.2.2.1.ne' hl.2.2.2.1.ne']
      ring

theorem hit_sum (s : State n) : (∑ x, hit s x) = (s.wins.card:ℝ) := by
  simp [hit,← sum_filter]

theorem mean_sum (c : Params n) :
    c.output.mean = ∑ x, c.expect (fun t => hit t x) := by
  rw [output,Process.law_mean]
  unfold expect
  rw [← Process.run_sum]
  exact Process.run_congr fun t _ => (hit_sum t).symm

theorem mean_upper (c : Params n) : c.output.mean ≤ ∑ x, c.u x :=
  c.mean_sum.trans_le (sum_le_sum (fun x _ => c.hit_upper x))

end
end RandomGrid.Scan.Params
