import RandomGrid.Grow

/-! On a violation the total available extension weight is large.
A previously used point removes at most one capped trial. -/
namespace RandomGrid.Scan.Params
open Finset Real
noncomputable section
open scoped Classical
variable {n : ℕ} {c : Params n} {s : State n} {x y i : Point n} {F : Finset (Point n)}
attribute [local irreducible] options

def markedProduct (s : State n) (F : Finset (Point n)) := ∏ i ∈ F, markWeight s i

theorem Reached.marked_nn (hs : c.Reached s) (F : Finset (Point n)) :
    0 ≤ markedProduct s F := prod_nonneg (fun i _ => c.mark_nn hs i)

theorem Reached.win_product (hs : c.Reached s) (hw : F ⊆ s.wins) :
    1 ≤ markedProduct s F := by
  unfold markedProduct
  refine le_trans (show (1:ℝ) ≤ ∏ _i ∈ F, (1:ℝ) by simp) ?_
  refine prod_le_prod (fun _ _ => zero_le_one) ?_
  intro j hj
  rw [markWeight,hit,if_pos (hw hj)]
  linarith [(hs.record_nn j none).1]

theorem Reached.lower_step (hs : c.Reached s) (ho : off x y i) (hi : i ∉ F) :
    markedProduct s F*c.portion s x y i ≤
      ∑ A ∈ c.options F x y i, ∑ B ∈ c.options F y x i, markedProduct s (enlarge F i A B) := by
  have hn (A B : Finset (Point n)) := hs.marked_nn (enlarge F i A B)
  rw [portion]
  split
  next h =>
    obtain ⟨A,ha,ha'⟩ := witness_option (F := F) ho h.1
    obtain ⟨B,hb,hb'⟩ := witness_option (F := F) (off_swap ho) h.2
    have he : ExtensionOK c x y F i A B := ⟨ho,hi,ha,hb⟩
    have hh := (single_le_sum (s := c.options F y x i) (fun j _ => hn A j) hb).trans
      (single_le_sum (s := c.options F x y i) (fun T _ =>
        sum_nonneg (s := c.options F y x i) (fun j _ => hn T j)) ha)
    refine le_trans ?_ hh
    have hu : s.trial i ≤ markWeight s i := le_add_of_nonneg_right
      (show 0 ≤ hit s i by unfold hit; split <;> norm_num)
    have hp := hs.marked_nn F
    have hm := mul_nonneg hp (c.mark_nn hs i)
    unfold markedProduct
    rw [he.product]
    exact (mul_le_mul_of_nonneg_left hu hp).trans
      ((le_mul_of_one_le_right hm (hs.win_product ha')).trans
        (le_mul_of_one_le_right (mul_nonneg hm (hs.marked_nn A)) (hs.win_product hb')))
  next =>
    rw [mul_zero]
    exact sum_nonneg fun A _ => sum_nonneg fun B _ => hn A B

theorem Reached.available (hs : c.Reached s) (F : Finset (Point n)) (x y : Point n) :
    s.Q x y ≤ (∑ i ∈ outside x y \ F, c.portion s x y i) + F.card*c.β := by
  refine (hs.Q_witness x y).trans ?_
  have heq : outside x y \ (outside x y ∩ F) = outside x y \ F := by
    ext i
    simp only [mem_sdiff,mem_inter]
    tauto
  rw [← sum_sdiff (f := c.portion s x y) (inter_subset_left : outside x y ∩ F ⊆ outside x y),heq]
  refine add_le_add le_rfl ?_
  have he := sum_le_card_nsmul (outside x y ∩ F) (c.portion s x y) c.β
    (fun i _ => (hs.portion_bounds x y i).2)
  rw [nsmul_eq_mul] at he
  exact he.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (card_le_card (inter_subset_right : outside x y ∩ F ⊆ F))) c.beta.1)

def violation (c : Params n) (x y : Point n) (s : State n) := c.ρ < s.Q x y
def excess (c : Params n) (x y : Point n) (F : Finset (Point n)) (s : State n) :=
  if c.violation x y s then markedProduct s F else 0

theorem Reached.grow_lower (hs : c.Reached s) (x y : Point n)
    (hb : F.card*c.β ≤ c.ρ/2) :
    c.ρ/2*c.excess x y F s ≤ c.grow x y F (fun T => c.excess x y T s) := by
  by_cases he : c.violation x y s
  · have hu : c.ρ/2 ≤ ∑ i ∈ outside x y \ F, c.portion s x y i := by
      unfold violation at he
      linarith [hs.available F x y]
    simp only [grow,excess,if_pos he]
    rw [mul_comm]
    refine (mul_le_mul_of_nonneg_left hu (hs.marked_nn F)).trans ?_
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    obtain ⟨ho,hf⟩ := mem_sdiff.mp hi
    exact hs.lower_step (mem_filter.mp ho).2 hf
  · simp [grow,excess,he]

end
end RandomGrid.Scan.Params
