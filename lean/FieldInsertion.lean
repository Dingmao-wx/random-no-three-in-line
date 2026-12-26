import FieldIndependence

/-! Add-one identities for the independent field on an arbitrary finite set. -/
namespace Conditioning.Pattern
open Finset Factorial Filter Topology
noncomputable section
variable {α : Type*} [DecidableEq α] [Fintype α] {q : α → ℝ}

theorem field_insert (q : α → ℝ) (x : α) (g : Finset α → ℝ) :
    (∑ S ∈ (univ : Finset α).powerset, fieldWeight q S * (if x ∈ S then g S else 0)) =
    q x * ∑ S ∈ (univ : Finset α).powerset, fieldWeight q S * g (insert x S) := by
  have h (V : Finset α) (hx : x ∉ V) :
      localAvg q (insert x V) (fun S => if x ∈ S then g S else 0) =
      q x * localAvg q (insert x V) (fun S => g (insert x S)) := by
    have hz : localAvg q V (fun S => if x ∈ S then g S else 0) = 0 := by
      apply sum_eq_zero
      intro S hs
      simp [show x ∉ S from fun hm => hx (mem_powerset.mp hs hm)]
    rw [avg_step q hx,avg_step q hx,hz]
    simp only [mem_insert_self,if_true,insert_idem]
    ring
  have h' := h (univ.erase x) (by simp)
  rw [insert_erase (mem_univ x)] at h'
  exact h'

theorem field_single (q : α → ℝ) (x : α) :
    (∑ S ∈ (univ : Finset α).powerset, fieldWeight q S * (if x ∈ S then 1 else 0)) = q x := by
  simpa only [mul_one,field_total] using field_insert q x (fun _ => 1)

theorem field_size (q : α → ℝ) (g : Finset α → ℝ) :
    (∑ S ∈ (univ : Finset α).powerset, fieldWeight q S * (S.card * g S)) =
    ∑ x, q x * ∑ S ∈ (univ : Finset α).powerset, fieldWeight q S * g (insert x S) := by
  simp_rw [← field_insert]
  rw [sum_comm (s := (univ : Finset α))]
  refine sum_congr rfl fun S _ => ?_
  rw [← mul_sum,← sum_filter]
  simp

variable {M : Type*} [AddCommMonoid M]

def sectionTest (m : α → M) (f : M → ℝ) (k : ℕ) (S : Finset α) : ℝ :=
  if S.card = k then f (∑ x ∈ S, m x) else 0

def janossy (q : α → ℝ) (m : α → M) (f : M → ℝ) (k : ℕ) :=
  evaluate (fieldWeight q) id (sectionTest m f k)

omit [DecidableEq α] [Fintype α] in
theorem section_le {f : M → ℝ} (hf : ∀ a, |f a| ≤ 1) (m : α → M) (k : ℕ)
    (S : Finset α) : |sectionTest m f k S| ≤ 1 := by
  unfold sectionTest
  split
  · exact hf _
  · norm_num

theorem janossy_le (hq : ∀ x, q x ∈ Set.Icc (0:ℝ) 1) (m : α → M)
    {f : M → ℝ} (hf : ∀ a, |f a| ≤ 1) (k : ℕ) : |janossy q m f k| ≤ 1 := by
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (field_total q).le)
  refine sum_le_sum fun S _ => ?_
  rw [abs_mul,abs_of_nonneg (field_nn hq _)]
  exact mul_le_of_le_one_right (field_nn hq _) (section_le hf m k S)

theorem janossy_step (hq : ∀ x, q x ∈ Set.Icc (0:ℝ) 1) (m : α → M)
    {f : M → ℝ} (hf : ∀ a, |f a| ≤ 1) (k : ℕ) :
    |((k:ℝ)+1)*janossy q m f (k+1) -
      ∑ x, q x * janossy q m (fun a => f (m x + a)) k| ≤ 2 * ∑ x, q x ^ 2 := by
  have he : ((k:ℝ)+1)*janossy q m f (k+1) =
      ∑ x, q x * ∑ S ∈ (univ : Finset α).powerset,
        fieldWeight q S * sectionTest m f (k+1) (insert x S) := by
    rw [← field_size,janossy,evaluate,mul_sum]
    refine sum_congr rfl fun S _ => ?_
    by_cases h : S.card = k+1
    · simp only [id_eq,sectionTest,h,if_true,Nat.cast_add,Nat.cast_one]
      ring
    · simp [sectionTest,h]
  rw [he,← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [← mul_sub,abs_mul,abs_of_nonneg (hq x).1,show 2 * q x ^ 2 = q x * (2 * q x) by ring]
  apply mul_le_mul_of_nonneg_left _ (hq x).1
  rw [janossy,evaluate,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  conv_rhs => rhs; rw [← field_single q x]
  rw [mul_sum]
  refine sum_le_sum fun S _ => ?_
  rw [id_eq,← mul_sub,abs_mul,abs_of_nonneg (field_nn hq _)]
  by_cases hx : x ∈ S
  · rw [if_pos hx,mul_one,mul_comm 2]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (field_nn hq _)
    exact (add_le_add (section_le hf _ _ _) (section_le (fun a => hf (m x + a)) _ _ _)).trans
      (by norm_num)
  · simp [sectionTest,hx,sum_insert]

end
end Conditioning.Pattern
