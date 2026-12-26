import DistinctWeights
import IsolateConcentration

/-! Charge illegal configurations to one point on a joining line. -/
namespace Conditioning.Square
open Finset Real RandomGrid RandomGrid.Scan Decouple
noncomputable section
open scoped Classical

variable {n : ℕ} {x y z : Point n} {I : Finset (Point n)} {p C : ℝ}

open Conditioning.Factorial

theorem double_cap (I : Finset (Point n)) (f : Point n → Point n → ℝ)
    {b : ℝ} (hb : 0 ≤ b) (hf : ∀ x y, f x y ≤ b) :
    (∑ x ∈ I, ∑ y ∈ I.erase x, f x y) ≤ (I.card:ℝ)^2*b := by
  rw [sq,mul_assoc,← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro x _
  refine (sum_le_card_nsmul _ _ b (fun y _ => hf x y)).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card (erase_subset ..)) hb

theorem joining_card (I : Finset (Point n)) :
    ((joining I).card:ℝ) ≤ (I.card:ℝ)^2*n := by
  refine le_trans ?_ (double_cap I lineLoad (by positivity) load_bound)
  have he (S : Finset (Point n)) : (∑ _ ∈ S, (1:ℝ)) = S.card := by simp
  rw [← he,joining]
  refine (sum_cover _ _ _ (fun _ => zero_le_one)).trans ?_
  apply sum_le_sum
  intro x _
  refine (sum_cover _ _ _ (fun _ => zero_le_one)).trans ?_
  apply sum_le_sum
  intro y _
  rw [he]
  exact adjacent_bound ..

def momentCost (k : ℕ) (C : ℝ) :=
  4*(1+C)*exp (4*(1+C)*(((k:ℝ)+1)^2*(C+18*C^3)))

def charge (p : ℝ) (k : ℕ) (C : ℝ) (U : Finset (Point n)) (x : Point n) :=
  (if x ∈ joining U then (1:ℝ) else 0) + momentCost k C * ∑ y ∈ U, pairError p x y

theorem charge_nn (hp : 0 ≤ p) (k : ℕ) (hc : 0 ≤ C) (U : Finset (Point n)) (x : Point n) :
    0 ≤ charge p k C U x :=
  add_nonneg (by split <;> norm_num) (mul_nonneg (by unfold momentCost; positivity)
    (sum_nonneg fun _ _ => pair_error_nonneg hp ..))

theorem illegal_charge (hi : ¬ RandomGrid.Legal I) (hp : 0 ≤ p) (k : ℕ) (hc : 0 ≤ C) :
    1 ≤ ∑ x ∈ I, charge p k C (I.erase x) x := by
  unfold RandomGrid.Legal at hi
  push_neg at hi
  obtain ⟨x,hx,y,hy,z,hz,hxy,hyz,hxz,hd⟩ := hi
  have hj : z ∈ joining (I.erase z) :=
    mem_biUnion.mpr ⟨x,mem_erase.mpr ⟨hxz,hx⟩,mem_biUnion.mpr
      ⟨y,mem_erase.mpr ⟨Ne.symm hxy,mem_erase.mpr ⟨hyz,hy⟩⟩,
        adjacent_iff.mpr ⟨Ne.symm hxy,Ne.symm hxz,Ne.symm hyz,hd⟩⟩⟩
  refine le_trans ?_ (single_le_sum (f := fun x => charge p k C (I.erase x) x)
    (fun _ _ => charge_nn hp k hc ..) hz)
  change 1 ≤ charge p k C (I.erase z) z
  rw [charge,if_pos hj]
  exact le_add_of_nonneg_right (mul_nonneg (by unfold momentCost; positivity)
    (sum_nonneg fun _ _ => pair_error_nonneg hp ..))

theorem joint_defect {k : ℕ} (hi : I.card = k+1) (hp : 0 < p) (hu : p ≤ 1/2) (hc : p*n ≤ C) :
    |jointMass I p - weight (siteProb p) I| ≤
      weight (siteProb p) I * ∑ x ∈ I, charge p k C (I.erase x) x := by
  have hb := (mul_nonneg hp.le (Nat.cast_nonneg (α := ℝ) n)).trans hc
  have hs := separate_pos I hp hu
  rw [show weight (siteProb p) I = separateMass I p by
    simp [weight,siteProb,prod_mul_distrib,separateMass]]
  by_cases hl : RandomGrid.Legal I
  · obtain ⟨hj,he⟩ := pencil_log_compare hl hp hu hc
    have ha := double_cap I (pairError p) (by positivity : 0 ≤ C+18*C^3)
      (fun x y => pair_error_max x y hp.le hc)
    rw [hi,Nat.cast_add,Nat.cast_one] at ha
    have ht : pairSum I (pairError p) ≤ ((k:ℝ)+1)^2*(C+18*C^3) := by
      unfold pairSum
      linarith only [ha,show 0 ≤ ((k:ℝ)+1)^2*(C+18*C^3) by positivity]
    refine (relative_error hj hs he (mul_le_mul_of_nonneg_left ht (by positivity))).trans ?_
    apply mul_le_mul_of_nonneg_left _ hs.le
    have hm : 0 ≤ momentCost k C := by unfold momentCost; positivity
    have hd : 0 ≤ pairSum I (pairError p) := div_nonneg
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => pair_error_nonneg hp.le ..) (by norm_num)
    have hx := mul_nonneg hm hd
    simp only [charge,sum_add_distrib,← mul_sum]
    refine le_trans ?_ (le_add_of_nonneg_left (sum_nonneg fun _ _ => by split <;> norm_num))
    unfold momentCost pairSum at *
    linarith only [hx]
  · rw [joint_impossible hl,zero_sub,abs_neg,abs_of_pos hs]
    exact le_mul_of_one_le_right hs.le (illegal_charge hl hp.le k hb)

theorem charge_row (R U : Finset (Point n)) {k : ℕ} (hs : U.card = k)
    (hp : 0 ≤ p) (hc : 0 ≤ C) {B : ℝ} (hb : 0 ≤ B) (hq : ∀ x : Point n, siteProb p x ≤ B) :
    (∑ x ∈ R \ U, siteProb p x * charge p k C U x) ≤
      B * ((k:ℝ)^2*n + momentCost k C * (k * errorRow n p)) := by
  refine (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hq x)
    (charge_nn hp k hc U x)).trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hb
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => charge_nn hp k hc ..)).trans ?_
  simp only [charge,sum_add_distrib,← mul_sum]
  apply add_le_add
  · rw [← sum_filter,show univ.filter (fun x => x ∈ joining U) = joining U by ext; simp,
      sum_const,nsmul_eq_mul,mul_one]
    simpa only [hs] using joining_card U
  · apply mul_le_mul_of_nonneg_left _ (by unfold momentCost; positivity)
    rw [sum_comm,← hs,← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro y _
    simp_rw [fun x => pair_error_symm p x y]
    exact pair_error_row y hp

def regionMoment (R : Finset (Point n)) (p : ℝ) (k : ℕ) :=
  ∑ s ∈ (univ : Finset (Point n)).powerset,
    (((R ∩ iso (triples n) s).card.descFactorial k):ℝ) * bernWeight univ p s

theorem moment_expansion (R : Finset (Point n)) (p : ℝ) (k : ℕ) :
    regionMoment R p k = (k.factorial:ℝ) * ∑ I ∈ R.powersetCard k, jointMass I p := by
  simp_rw [jointMass,prob_sum,sum_filter]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro s _
  rw [← sum_filter,show (R.powersetCard k).filter (fun I => I ⊆ iso (triples n) s) =
    (R ∩ iso (triples n) s).powersetCard k by
      ext; simp only [mem_filter,mem_powersetCard,subset_inter_iff]; tauto,
    sum_const,nsmul_eq_mul,card_powersetCard,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul,mul_assoc]

end
end Conditioning.Square
