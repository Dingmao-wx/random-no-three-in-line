import RandomGrid.Charge
import RandomGrid.Compensation
import RandomGrid.Stable

/-! Mixed moment inequality with a predictable budget for each pair.
The tracking rules below are hypotheses on the concrete process. -/
namespace RandomGrid.Scan
open Finset Real
noncomputable section
open scoped Classical
variable {ι σ α : Type*}

def pairBudget (S : Finset α) (B : α → α → ℝ) :=
  ∑ x ∈ S, ∑ y ∈ S, if x ≠ y then 2*B x y else 0

structure Tracks (P : Process ι σ) (I : List ι → σ → Prop)
    (S : Finset α) (F : List ι → σ → α → ℝ) (B : σ → α → α → ℝ)
    (U A : ι → σ → α → Prop) : Prop where
  stable : P.Stable I
  small : ∀ i l t, I (i::l) t → P.prob i t ≤ 1/2
  single : ∀ i l t, I (i::l) t → countOn S (A i t) ≤ 1
  nn : ∀ l t, I l t → ∀ x ∈ S, 0 ≤ F l t x
  remains : ∀ t, I [] t → ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 0 ≤ B t x y
  factor : ∀ i l t, I (i::l) t → ∀ b : Bool, (b = true → 0 < P.prob i t) →
    ∀ x ∈ S, F l (P.next i t b) x ≤
      F (i::l) t x * multiplier (P.prob i t) b (U i t) (A i t) x
  spend : ∀ i l t, I (i::l) t → ∀ b : Bool, (b = true → 0 < P.prob i t) →
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      B (P.next i t b) x y + (if U i t x ∧ U i t y then P.prob i t else 0) ≤ B t x y

variable {P : Process ι σ} {I : List ι → σ → Prop} {S : Finset α}
    {F : List ι → σ → α → ℝ} {B : σ → α → α → ℝ} {U A : ι → σ → α → Prop}

theorem Tracks.local_bound (h : Tracks P I S F B U A)
    (i : ι) (l : List ι) (t : σ) (ht : I (i::l) t) :
    P.step i t (fun u => compensated S (F l u) (pairBudget S (B u))) ≤
      compensated S (F (i::l) t) (pairBudget S (B t)) := by
  have hp : P.prob i t ∈ Set.Icc (0:ℝ) (1/2) := ⟨(P.valid i t).1,h.small i l t ht⟩
  have hf := h.stable.fail i l t ht (by linarith [hp.2])
  apply compensated_step (G := fun b => F l (P.next i t b))
    (b := fun b => pairBudget S (B (P.next i t b))) (U := U i t)
    hp (h.single i l t ht) (h.nn _ _ ht) (h.nn _ _ hf)
    (h.factor i l t ht false (by simp))
  · exact charge_spend (h.spend i l t ht false (by simp))
  · exact fun hu => h.nn _ _ (h.stable.pass i l t ht hu)
  · exact fun hu => h.factor i l t ht true (fun _ => hu)
  · exact fun hu => charge_spend (h.spend i l t ht true (fun _ => hu))

theorem Tracks.mixed (h : Tracks P I S F B U A) {l : List ι} {s : σ}
    (hs : I l s) (hi : ∀ x ∈ S, F l s x = 1) :
    P.run l s (fun t => ∏ x ∈ S, F [] t x) ≤ exp (pairBudget S (B s)) := by
  have he : compensated S (F l s) (pairBudget S (B s)) = exp (pairBudget S (B s)) := by
    rw [compensated,prod_eq_one hi,one_mul]
  refine le_trans ?_ he.le
  apply h.stable.upper (fun l t => compensated S (F l t) (pairBudget S (B t))) hs h.local_bound
  intro t ht
  refine le_mul_of_one_le_right (prod_nonneg (h.nn [] t ht)) (one_le_exp ?_)
  apply sum_nonneg
  intro x hx
  apply sum_nonneg
  intro y hy
  split
  next he => exact mul_nonneg (by norm_num) (h.remains t ht x hx y hy he)
  next => exact le_rfl

end
end RandomGrid.Scan
