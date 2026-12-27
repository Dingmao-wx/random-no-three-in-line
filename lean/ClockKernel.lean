import ClockEntropy

/-! Deletion sets in the path comparison. This bound allows any two
laws, including deterministic coordinates and simultaneous losses. -/
namespace Conditioning.Clocks
open Finset
noncomputable section
open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α]
variable {f : Finset α → ℝ} {P Q : Finset α → ℝ}

def change (f : Finset α → ℝ) (x : α) := f {x} - f ∅

omit [Fintype α] [DecidableEq α] in
theorem change_bound (hf : ∀ A, f A ∈ Set.Icc (0:ℝ) 1) (x : α) :
    |change f x| ≤ 1 := by
  rw [change,abs_le]
  constructor <;> linarith [(hf {x}).1,(hf {x}).2,(hf ∅).1,(hf ∅).2]

omit [Fintype α] [DecidableEq α] in
theorem single_error (hf : ∀ A, f A ∈ Set.Icc (0:ℝ) 1) (A : Finset α) :
    |f A - f ∅ - ∑ x ∈ A, change f x| ≤ pairs A := by
  by_cases h : A.card = 0
  · rw [card_eq_zero.mp h]; simp [pairs]
  by_cases h1 : A.card = 1
  · obtain ⟨x,rfl⟩ := card_eq_one.mp h1
    simp [pairs,change]
  have h2 : (2:ℝ) ≤ A.card := by exact_mod_cast (show 2 ≤ A.card by omega)
  have hm := sum_le_sum (s := A) (fun x _ => (hf {x}).2)
  rw [sum_const,nsmul_eq_mul,mul_one] at hm
  have hp : 0 ≤ ∑ x ∈ A, f {x} := sum_nonneg fun x _ => (hf {x}).1
  simp only [change,sum_sub_distrib,sum_const,nsmul_eq_mul,pairs]
  rw [abs_le]
  have hh : (A.card : ℝ) ≤ (A.card:ℝ)*((A.card:ℝ)-1) := by
    nlinarith
  constructor <;> nlinarith [(hf A).1,(hf A).2,(hf ∅).1,(hf ∅).2]

def pairMean (P : Finset α → ℝ) := ∑ A, P A * pairs A
def evalLaw (P : Finset α → ℝ) (f : Finset α → ℝ) := ∑ A, P A * f A

theorem kernel_linear (hp : ∀ A, 0 ≤ P A) (ht : ∑ A, P A = 1)
    (hf : ∀ A, f A ∈ Set.Icc (0:ℝ) 1) :
    |evalLaw P f - f ∅ - ∑ x, hit P x * change f x| ≤ pairMean P := by
  have h : |∑ A, P A * (f A - f ∅ - ∑ x ∈ A, change f x)| ≤ pairMean P := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun A _ => ?_)
    rw [abs_mul,abs_of_nonneg (hp A)]
    exact mul_le_mul_of_nonneg_left (single_error hf A) (hp A)
  simp only [mul_sub,sum_sub_distrib] at h
  rw [← sum_mul,ht,one_mul,aggregate] at h
  exact h

theorem kernel_compare (hp : ∀ A, 0 ≤ P A) (ht : ∑ A, P A = 1)
    (hq : ∀ A, 0 ≤ Q A) (hu : ∑ A, Q A = 1)
    (hf : ∀ A, f A ∈ Set.Icc (0:ℝ) 1) :
    |evalLaw P f - evalLaw Q f| ≤
      (∑ x, |hit P x - hit Q x|) + pairMean P + pairMean Q := by
  have h : |(∑ x, hit P x * change f x) - ∑ x, hit Q x * change f x| ≤
      ∑ x, |hit P x - hit Q x| := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    rw [← sub_mul,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (change_bound hf x)
  rw [abs_le] at h ⊢
  have a := abs_le.mp (kernel_linear hp ht hf)
  have b := abs_le.mp (kernel_linear hq hu hf)
  constructor <;> linarith

def pin (q : α → ℝ) (x y : α) := if y = x then 1 else q y

theorem pin_mass (q : α → ℝ) (x : α) (A : Finset α) :
    (if x ∈ A then independent q A else 0) =
       q x * independent (pin q x) A := by
  unfold independent
  rw [← mul_prod_erase univ (fun i => if i ∈ A then q i else 1-q i) (mem_univ x),
    ← mul_prod_erase univ (fun i => if i ∈ A then pin q x i else 1-pin q x i) (mem_univ x)]
  have he : (∏ i ∈ univ.erase x, if i ∈ A then pin q x i else 1-pin q x i) =
      ∏ i ∈ univ.erase x, if i ∈ A then q i else 1-q i := by
    apply prod_congr rfl
    intro i hi
    simp [pin,(mem_erase.mp hi).1]
  rw [he]
  by_cases h : x ∈ A <;> simp [h,pin]

theorem independent_hit (q : α → ℝ) (x : α) : hit (independent q) x = q x := by
  simp only [hit,pin_mass,← mul_sum,independent_sum,mul_one]

theorem independent_mean (q : α → ℝ) :
    ∑ A, independent q A * (A.card : ℝ) = ∑ x, q x := by
  simpa only [independent_hit,sum_const,nsmul_eq_mul,mul_one] using
    aggregate (independent q) (fun _ => 1)

theorem independent_pairs {q : α → ℝ} (hq : ∀ x, 0 ≤ q x) :
    pairMean (independent q) ≤ (∑ x, q x)^2 := by
  have h (A : Finset α) :
      independent q A * pairs A = ∑ x, q x * (independent (pin q x) A * ((A.card:ℝ)-1)) := by
    simp_rw [← mul_assoc,← pin_mass,ite_mul,zero_mul]
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,pairs]
    ring
  rw [pairMean]
  simp_rw [h]
  rw [sum_comm,sq,sum_mul]
  apply sum_le_sum
  intro x _
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hq x)
  simp only [mul_sub,mul_one,sum_sub_distrib,independent_mean,independent_sum]
  have he (i : α) : pin q x i ≤ q i + if i = x then 1 else 0 := by
    by_cases hx : i = x
    · simp [pin,hx,hq]
    · simp [pin,hx]
  have ht := sum_le_sum (s := univ) (fun i _ => he i)
  rw [sum_add_distrib,sum_ite_eq',if_pos (mem_univ x)] at ht
  linarith

theorem next_deletion (hp : ∀ A, 0 ≤ P A) (ht : ∑ A, P A = 1)
    {q : α → ℝ} (hq : ∀ x, q x ∈ Set.Icc (0:ℝ) 1)
    (hf : ∀ A, f A ∈ Set.Icc (0:ℝ) 1) :
    |evalLaw P f - evalLaw (independent q) f| ≤
      (∑ x, |hit P x - q x|) + pairMean P + (∑ x, q x)^2 := by
  have hn (A : Finset α) : 0 ≤ independent q A := by
    unfold independent
    apply prod_nonneg
    intro x _
    exact ite_nonneg (hq x).1 (sub_nonneg.mpr (hq x).2)
  have h := kernel_compare hp ht hn (independent_sum q) hf
  simp only [independent_hit] at h
  exact h.trans (add_le_add le_rfl (independent_pairs fun x => (hq x).1))

end
end Conditioning.Clocks
