import RandomGrid.SparseProduct
import RandomGrid.TiltedEvent

/-! Iterate the ordered-pair estimate on high risk. At each stage
the deterministic lower mass is log(n)/5 and the base mass is at
most log(n)/1000. -/
namespace RandomGrid.Scan.Params
open Finset Real
noncomputable section
open scoped Classical
variable {n m : ℕ} {c : Params n} {s : State n} {x : Point n}
  {A B : Finset (Point n)} {e : Edge n}

def largePart (x : Point n) (A B : Finset (Point n)) (s : State n) :=
  if logN n/4 < I x s then payment s x A B else 0

theorem Good.pay_step (g : c.Good x A B) (h : c.Tuning)
    (he : e ∈ c.eligible x (A ∪ B)) (s : State n) :
    payment s x (insert e.1 A) (insert e.2 B) = payment s x A B * paid s e ∧
    c.price (insert e.1 A) (insert e.2 B) = c.price A B * (c.u e.1*c.u e.2) := by
  obtain ⟨hj,hi,_⟩ := g.extend h he
  have ha : e.1 ∉ A := fun hm => hj (mem_union_left _ hm)
  have hb : e.2 ∉ B := fun hm => hi (mem_union_right _ hm)
  simp only [payment,paid,price,prod_insert ha,prod_insert hb]
  constructor <;> ring

theorem Good.mass_step (g : c.Good x A B) (h : c.Tuning) (hl : 200 ≤ logN n)
    (hf : ((A ∪ B).card:ℝ) ≤ 2*logN n) (hs : c.process.Reach (order n) (initial n) s) :
    logN n/5 * largePart x A B s ≤
      ∑ e ∈ c.eligible x (A ∪ B), largePart x (insert e.1 A) (insert e.2 B) s := by
  by_cases hi : logN n/4 < I x s
  · simp only [largePart,if_pos hi]
    have he := mul_le_mul_of_nonneg_left (h.available_pairs hs hl g.absent hf hi)
      ((c.reached_final hs).payment_nn x A B)
    rw [mul_comm,mul_sum] at he
    exact he.trans_eq (sum_congr rfl fun e hm => (g.pay_step h hm s).1.symm)
  · simp [largePart,hi]

theorem pair_size (A B : Finset (Point n)) (e : Edge n) :
    (insert e.1 A ∪ insert e.2 B).card ≤ (A ∪ B).card+2 := by
  have he : insert e.1 A ∪ insert e.2 B = insert e.1 (insert e.2 (A ∪ B)) := by
    ext; simp only [mem_union,mem_insert]; tauto
  rw [he]
  exact (card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) 1)

theorem high_iteration (h : c.Prepared) (hl : 200 ≤ logN n)
    (m : ℕ) (g : c.Good x A B) (hf : ((A ∪ B).card:ℝ)+2*m ≤ 2*logN n) :
    c.expect (largePart x A B) ≤ exp 1*(1/200)^m*c.price A B := by
  induction m generalizing A B with
  | zero =>
    simp only [Nat.cast_zero,mul_zero,add_zero] at hf
    rw [pow_zero,mul_one]
    refine le_trans (Process.run_mono ?_) (g.moment h.toTuning hl hf)
    intro t ht
    unfold largePart
    split
    · exact le_rfl
    · exact (c.reached_final ht).payment_nn _ _ _
  | succ m ih =>
    rw [Nat.cast_succ] at hf
    have hp := h.log_pos
    have hb : ((A ∪ B).card:ℝ) ≤ 2*logN n := by linarith [Nat.cast_nonneg (α := ℝ) m]
    let R := exp 1*(1/200)^m*c.price A B
    have hr : 0 ≤ R := by have := c.price_nn A B; unfold R; positivity
    have he (e : Edge n) (hm : e ∈ c.eligible x (A ∪ B)) :
        c.expect (largePart x (insert e.1 A) (insert e.2 B)) ≤ R*(c.u e.1*c.u e.2) := by
      have hu : ((insert e.1 A ∪ insert e.2 B).card:ℝ) ≤ ((A ∪ B).card:ℝ)+2 := by
        exact_mod_cast pair_size A B e
      refine (ih (g.extend h.toTuning hm).2.2 (by linarith)).trans_eq ?_
      rw [(g.pay_step h.toTuning hm (initial n)).2]
      exact (mul_assoc _ _ _).symm
    have ht := sum_le_sum he
    unfold expect at ht ⊢
    rw [← Process.run_sum,← mul_sum] at ht
    have hu := ht.trans (mul_le_mul_of_nonneg_left
      ((c.base_pairs x (A ∪ B)).trans (h.risk_le x)) hr)
    apply le_of_mul_le_mul_left _ (show 0 < logN n/5 by positivity)
    rw [← Process.run_mul]
    refine le_trans (Process.run_mono (fun t hs => g.mass_step h.toTuning hl hb hs))
      (hu.trans_eq ?_)
    rw [pow_succ]
    unfold R
    ring

end
end RandomGrid.Scan.Params
