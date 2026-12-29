import SliceAverage

/-! A mixed deletion sum averaged over two nested uniform samples. -/
namespace SliceLaw
open Finset
noncomputable section
variable {α : Type*}

def cube (g : Finset α → ℝ) (Q : Finset α) :=
  ∑ D ∈ Q.powerset, (-1:ℝ)^D.card * g D

/-- The ordinary q-th forward difference, in binomial form. -/
def delta (q k : ℕ) (g : ℕ → ℝ) :=
  ∑ i ∈ range (q+1), ((-1:ℝ)^i * q.choose i) * g (k+q-i)

theorem cube_group {Q : Finset α} {q : ℕ} (c : Q.card = q) (g : Finset α → ℝ) :
    cube g Q = ∑ i ∈ range (q+1), ((-1:ℝ)^i * q.choose i) * avg Q i g := by
  rw [cube,sum_powerset,c]
  refine sum_congr rfl ?_
  intro i hi
  have p := (pos_choose (Nat.le_of_lt_succ (mem_range.mp hi))).ne'
  rw [avg,c,mul_assoc,← mul_assoc (q.choose i : ℝ),mul_inv_cancel₀ p,one_mul,mul_sum]
  exact sum_congr rfl fun D hD => by rw [(mem_powersetCard.mp hD).2]

variable [DecidableEq α]
theorem avg_cube (R : Finset α) {q : ℕ} (hq : q ≤ R.card) (g : Finset α → ℝ) :
    avg R q (cube g) =
    ∑ i ∈ range (q+1), ((-1:ℝ)^i * q.choose i) * avg R i g := by
  rw [avg_eq (fun Q hQ => cube_group (mem_powersetCard.mp hQ).2 g),avg_sum]
  refine sum_congr rfl ?_
  intro i hi
  rw [avg_mul,avg_inside R hq (Nat.le_of_lt_succ (mem_range.mp hi))]

theorem sample_delete (V : Finset α) {k l i : ℕ} (hk : k ≤ V.card)
    (hl : l ≤ k) (hi : i ≤ l) (g : Finset α → ℝ) :
    avg V k (fun F => avg F l (fun R => avg R i (fun D => g (F \ D)))) =
      avg V (k-i) g := by
  rw [← avg_inside V hk (Nat.sub_le k i)]
  apply avg_eq
  intro F hF
  have c := (mem_powersetCard.mp hF).2
  have b : l ≤ F.card := hl.trans c.ge
  rw [avg_inside F b hi, avg_compl F (hi.trans b),c]

theorem sample_cube (V : Finset α) {k l q : ℕ} (hk : k+q ≤ V.card)
    (hl : l ≤ k+q) (hq : q ≤ l) (g : Finset α → ℝ) :
    avg V (k+q) (fun F => avg F l (fun R =>
      avg R q (cube (fun D => g (F \ D))))) =
      delta q k (fun j => avg V j g) := by
  have e (F : Finset α) :
      avg F l (fun R => avg R q (cube (fun D => g (F \ D)))) =
        ∑ i ∈ range (q+1), ((-1:ℝ)^i * q.choose i) *
          avg F l (fun R => avg R i (fun D => g (F \ D))) := by
    rw [avg_eq (fun R hR => avg_cube R (hq.trans (mem_powersetCard.mp hR).2.ge)
      (fun D => g (F \ D))), avg_sum]
    exact sum_congr rfl fun i _ => avg_mul _ _ _ _
  rw [avg_eq (fun F _ => e F),avg_sum,delta]
  refine sum_congr rfl ?_
  intro i hi
  rw [avg_mul, sample_delete V hk hl ((Nat.le_of_lt_succ (mem_range.mp hi)).trans hq)]

end
end SliceLaw
