import PatternSieve

/-! A comparison inequality for any two random subsets of a finite space. -/
namespace Conditioning.Pattern
open Finset Factorial Filter Topology
noncomputable section
variable {α : Type*} [DecidableEq α] {S : Finset α} {x : α}
  {g : Finset α → ℝ} {B : ℝ}

variable [Fintype α]
variable {w u : Finset α → ℝ} {X Y : Finset α → Finset α}


def evaluate (w : Finset α → ℝ) (X : Finset α → Finset α) (g : Finset α → ℝ) :=
  ∑ s ∈ (univ : Finset α).powerset, w s * g (X s)

def inclusion (w : Finset α → ℝ) (X : Finset α → Finset α) (A : Finset α) :=
  ∑ s ∈ (univ : Finset α).powerset.filter (fun s => A ⊆ X s), w s

def layer (J : Finset α → ℝ) (k : ℕ) :=
  ∑ A ∈ (univ : Finset α).powersetCard k, J A

def discrepancy (J K : Finset α → ℝ) (k : ℕ) :=
  layer (fun A => |J A - K A|) k

def partialTest (J g : Finset α → ℝ) (m : ℕ) :=
  ∑ k ∈ range m, layer (fun A => J A * coeff g A) k

theorem layer_formula (w : Finset α → ℝ) (X : Finset α → Finset α)
    (f : Finset α → ℝ) (k : ℕ) :
    evaluate w X (fun S => ∑ A ∈ S.powersetCard k, f A) =
      layer (fun A => inclusion w X A * f A) k := by
  unfold evaluate layer inclusion
  simp_rw [sum_filter,sum_mul,ite_mul,zero_mul]
  rw [sum_comm (s := (univ : Finset α).powersetCard k)]
  apply sum_congr rfl
  intro s _
  rw [← sum_filter,show ((univ : Finset α).powersetCard k).filter (fun A => A ⊆ X s)
      = (X s).powersetCard k by ext; simp [mem_powersetCard,and_comm],mul_sum]

theorem layer_count (w : Finset α → ℝ) (X : Finset α → Finset α) (k : ℕ) :
    evaluate w X (fun S => (S.card.choose k:ℝ)) = layer (inclusion w X) k := by
  simpa only [sum_const,nsmul_eq_mul,mul_one,card_powersetCard] using
    layer_formula w X (fun _ => 1) k

theorem partial_formula (w : Finset α → ℝ) (X : Finset α → Finset α)
    (g : Finset α → ℝ) (m : ℕ) :
    evaluate w X (truncTest g m) = partialTest (inclusion w X) g m := by
  unfold evaluate
  simp_rw [trunc_layers,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  simpa only [evaluate,mul_sum] using layer_formula w X (coeff g) k

theorem partial_error (hw : ∀ s, 0 ≤ w s) (X : Finset α → Finset α)
    (hg : ∀ S, |g S| ≤ 1) (m : ℕ) :
    |evaluate w X g - partialTest (inclusion w X) g m| ≤
      2^m * layer (inclusion w X) m := by
  rw [← partial_formula,← layer_count,evaluate,evaluate,evaluate,← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)
  rw [← mul_sub,abs_mul,abs_of_nonneg (hw s),mul_left_comm (2^m:ℝ)]
  exact mul_le_mul_of_nonneg_left (by simpa only [mul_one] using trunc_error hg (X s) m) (hw s)

omit [DecidableEq α] in
theorem partial_diff (J K : Finset α → ℝ) (hg : ∀ S, |g S| ≤ 1) (m : ℕ) :
    |partialTest J g m - partialTest K g m| ≤
      ∑ k ∈ range m, 2^k * discrepancy J K k := by
  rw [partialTest,partialTest,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [discrepancy,layer,layer,layer,← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun A ha => ?_)
  rw [← sub_mul,abs_mul,mul_comm]
  have h := coeff_bound hg A
  rw [(mem_powersetCard.mp ha).2,mul_one] at h
  exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

def comparison (J K : Finset α → ℝ) (m : ℕ) :=
  2^m * layer J m + 2^m * layer K m + ∑ k ∈ range m, 2^k * discrepancy J K k

theorem pattern_bound (hw : ∀ s, 0 ≤ w s) (hu : ∀ s, 0 ≤ u s)
    (X Y : Finset α → Finset α) (hg : ∀ S, |g S| ≤ 1) (m : ℕ) :
    |evaluate w X g - evaluate u Y g| ≤ comparison (inclusion w X) (inclusion u Y) m := by
  have hl := partial_error hw X hg m
  have hr := partial_error hu Y hg m
  have he := partial_diff (inclusion w X) (inclusion u Y) hg m
  unfold comparison
  rw [abs_le] at hl hr he ⊢
  constructor <;> linarith

end
end Conditioning.Pattern
