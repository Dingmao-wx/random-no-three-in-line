import RandomGrid.Timeline

/-! Each positive change in log weight can be paid for by a
previously successful witness and the trial at the current site. -/
namespace RandomGrid.Scan.Params
open Finset Real
noncomputable section
open scoped Classical
variable {n : ℕ} {c : Params n} {l : List (Point n)} {s : State n}
  {i j x : Point n} {b : Bool}

abbrev Edge (n : ℕ) := Point n × Point n
def pairs (x : Point n) := (univ : Finset (Edge n)).filter (fun e => prior x e.1 e.2)
def paid (s : State n) (e : Edge n) := hit s e.1*s.trial e.2
def history (s : State n) (x : Point n) := ∑ e ∈ pairs x, paid s e

theorem hit_nn (s : State n) (j : Point n) : 0 ≤ hit s j := by
  unfold hit
  split <;> norm_num

theorem Reached.paid_nn (hs : c.Reached s) (e : Edge n) : 0 ≤ paid s e :=
  mul_nonneg (hit_nn _ _) (hs.record_nn e.2 none).1

theorem hit_mono (c : Params n) (s : State n) (i j : Point n) (b : Bool) :
    hit s j ≤ hit (c.next i s b) j := by
  by_cases h : j ∈ s.wins
  · cases b <;> simp [hit,next,h]
  · rw [hit,if_neg h]
    exact hit_nn _ _

theorem Timed.paid_mono (h : c.Timed (i::l) s) (b : Bool) (e : Edge n) :
    paid s e ≤ paid (c.next i s b) e := by
  refine mul_le_mul (hit_mono _ _ _ _ _) ?_ (h.state.record_nn e.2 none).1 (hit_nn _ _)
  by_cases he : e.2 = i
  · rw [he,(h.state.unseen h.fresh none).1]
    simpa only [next,if_pos rfl] using (c.probability_cap i s).1
  · simp only [next,if_neg he,le_refl]

theorem Timed.history_step (h : c.Timed (i::l) s) (x : Point n) (b : Bool) :
    history s x + (if c.changes s i x then c.probability i s else 0) ≤
      history (c.next i s b) x := by
  unfold history
  split
  next hc =>
    obtain ⟨j,hj,hp⟩ := h.witness hc
    have he : (j,i) ∈ pairs x := mem_filter.mpr ⟨mem_univ _,hp⟩
    have hz : paid s (j,i) = 0 := by simp [paid,(h.state.unseen h.fresh none).1]
    have hv : paid (c.next i s b) (j,i) = c.probability i s := by
      cases b <;> simp [paid,hit,next,hj]
    rw [← sum_erase_add _ _ he,← sum_erase_add _ (paid (c.next i s b)) he,hz,add_zero,hv]
    exact add_le_add (sum_le_sum (fun e _ => h.paid_mono b e)) le_rfl
  next =>
    rw [add_zero]
    exact sum_le_sum fun e _ => h.paid_mono b e

theorem log_increment {p β : ℝ} (hp : p ∈ Set.Icc (0:ℝ) β) (hb : β ≤ 1/2) :
    log (1/(1-p)) ∈ Set.Icc (0:ℝ) ((1+2*β)*p) := by
  have hd : 0 < 1-p := by linarith [hp.2]
  refine ⟨log_nonneg ((le_div_iff₀ hd).mpr (by linarith [hp.1])),
    (log_le_sub_one_of_pos (by positivity)).trans ?_⟩
  rw [sub_le_iff_le_add,div_le_iff₀ hd]
  have hh : p ≤ 2*β*(1-p) := by
    linarith [hp.2,mul_le_mul_of_nonneg_left (hp.2.trans hb) (hp.1.trans hp.2)]
  linarith [mul_le_mul_of_nonneg_right hh hp.1]

end
end RandomGrid.Scan.Params
