import RandomGrid.Coupling
import RandomGrid.Deletion

/-! Deterministic witnesses extracted from Lemma 5 and its application to
fixed grid layers. All probabilities are the actual finite product sums. -/
namespace RandomGrid.Coupling
open Finset Real
noncomputable section
variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
theorem Plan.witness (K : Plan V) (f : Finset V → Finset V → ℝ) :
    ∃ j, 0 < K.w j ∧ f (K.X j) (K.Y j) ≤ K.eval f := by
  have hp : ∃ j ∈ (univ : Finset K.idx), 0 < K.w j := by
    apply exists_lt_of_sum_lt (f := fun _ => (0:ℝ)) (g := K.w)
    rw [K.total, sum_const_zero]
    exact zero_lt_one
  by_contra! h
  have he : (∑ j, K.w j * K.eval f) < ∑ j, K.w j * f (K.X j) (K.Y j) := by
    apply sum_lt_sum
    · intro j _
      rcases (K.nn j).eq_or_lt with hj | hj
      · rw [← hj, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (h j hj).le hj.le
    · obtain ⟨j, hj, hw⟩ := hp
      exact ⟨j, hj, mul_lt_mul_of_pos_left (h j hw) hw⟩
  rw [← sum_mul, K.total, one_mul] at he
  exact lt_irrefl _ he

/-- Lemma 5, in the notation and parameter range of the manuscript. -/
theorem lemma5 (S : Finset V) (p q : V → ℝ) {u : ℝ} (hu : 2 ≤ u)
    (hr : ∀ i ∈ S, 0 < p i ∧ p i < q i ∧ q i ≤ 1 ∧ exp (2*u) ≤ q i / p i)
    (A B : Finset V → Prop) (hA : 0 < mass p S A) (hB : 0 < mass q S B) :
    ∃ K : Plan V, Supported K S A B ∧
      (∀ f, K.eval (fun X _ => f X) = cond p S A f) ∧
      (∀ f, K.eval (fun _ Y => f Y) = cond q S B f) ∧
      K.eval loss ≤ log (1 / mass p S A) / (u-1) +
        3 * exp (-u) * log (1 / mass q S B) := by
  have hp (i) (hi : i ∈ S) : p i ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(hr i hi).1.le, (hr i hi).2.1.le.trans (hr i hi).2.2.1⟩
  have hq (i) (hi : i ∈ S) : q i ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(hr i hi).1.le.trans (hr i hi).2.1.le, (hr i hi).2.2.1⟩
  have hd (i) (hi : i ∈ S) := (le_div_iff₀ (hr i hi).1).mp (hr i hi).2.2.2
  obtain ⟨K, hK⟩ := conditional_coupling S p q hu hp hq hd A B hA hB
  exact ⟨K, hK.support, hK.left, hK.right, by simpa only [one_div, log_inv, budget] using hK.bound⟩

theorem close_masks (S : Finset V) (p q : V → ℝ) {u : ℝ} (hu : 2 ≤ u)
    (hp : ∀ j ∈ S, p j ∈ Set.Icc (0:ℝ) 1)
    (hq : ∀ j ∈ S, q j ∈ Set.Icc (0:ℝ) 1)
    (hsep : ∀ j ∈ S, exp (2*u)*p j ≤ q j)
    (A B : Finset V → Prop) {D E : ℝ}
    (hA : exp (-D) ≤ mass p S A) (hB : exp (-E) ≤ mass q S B) :
    ∃ X Y, X ⊆ S ∧ Y ⊆ S ∧ A X ∧ B Y ∧
      ((X \ Y).card : ℝ) ≤ D / (u-1) + 3 * exp (-u) * E := by
  obtain ⟨K, hK⟩ := conditional_coupling S p q hu hp hq hsep A B
    ((exp_pos _).trans_le hA) ((exp_pos _).trans_le hB)
  obtain ⟨j, hj, he⟩ := K.witness loss
  obtain ⟨hs, ht, ha, hb⟩ := hK.support j hj
  have h₁ := log_le_log (exp_pos _) hA
  have h₂ := log_le_log (exp_pos _) hB
  rw [log_exp] at h₁ h₂
  refine ⟨K.X j, K.Y j, hs, ht, ha, hb, he.trans (hK.bound.trans ?_)⟩
  exact add_le_add (div_le_div_of_nonneg_right (by linarith) (by linarith))
    (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

def prob (S : Finset V) (p : ℝ) (A : Finset V → Prop) := mass (fun _ => p) S A

theorem prob_bern (S : Finset V) (p : ℝ) (A : Finset V → Prop) [DecidablePred A] :
    prob S p A = ∑ R ∈ S.powerset.filter A, bern S p R := by
  rw [sum_filter]
  unfold prob mass integral
  apply sum_congr rfl
  intro R _
  by_cases h : A R <;> simp [h, weight_const]

/-- The two events can be arbitrary subevents of the indicated size and
count conditions. No independence of the two conditional laws is assumed. -/
theorem amplify_count {n : ℕ} (S : Finset (Point n)) {p q u D E : ℝ}
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (hu : 2 ≤ u) (hsep : exp (2*u)*p ≤ q)
    (A B : Finset (Point n) → Prop) {j k d N : ℕ} {L H : ℝ}
    (ha : ∀ X, A X → L ≤ (Z X j : ℝ))
    (hb : ∀ Y, B Y → Y.card ≤ N ∧ (Z Y k : ℝ) ≤ H)
    (hs : k + d ≤ j) (hbudget : D / (u-1) + 3 * exp (-u) * E ≤ d)
    (hgap : H * ((N+d).choose (j-k) : ℝ) < L)
    (hA : exp (-D) ≤ prob S p A) :
    prob S q B < exp (-E) := by
  by_contra! hB
  obtain ⟨X, Y, _, _, hx, hy, hxy⟩ :=
    close_masks S (fun _ => p) (fun _ => q) hu (fun _ _ => hp) (fun _ _ => hq)
      (fun _ _ => hsep) A B hA hB
  have hd : (X \ Y).card ≤ d := by exact_mod_cast hxy.trans hbudget
  obtain ⟨hN, hH⟩ := hb Y hy
  have hxN : X.card ≤ N+d := by
    have hi : (X ∩ Y).card ≤ Y.card := card_le_card inter_subset_right
    have he := card_sdiff_add_card_inter X Y
    omega
  have hc := deletion_count (j := j) (k := k) X Y (by omega)
  have hm : Z X j ≤ Z Y k * (N+d).choose (j-k) :=
    hc.trans (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ hxN))
  have hr : (Z X j : ℝ) ≤ (Z Y k : ℝ) * ((N+d).choose (j-k) : ℝ) := by exact_mod_cast hm
  exact (not_le_of_gt hgap) ((ha X hx).trans (hr.trans (mul_le_mul_of_nonneg_right hH (by positivity))))

theorem amplify_maximum {n : ℕ} (S : Finset (Point n)) {p q u D E : ℝ}
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (hu : 2 ≤ u) (hsep : exp (2*u)*p ≤ q) {j k : ℕ}
    (hbudget : (k : ℝ) + (D / (u-1) + 3 * exp (-u) * E) < j)
    (hA : exp (-D) ≤ prob S p (fun X => j ≤ M X)) :
    prob S q (fun Y => M Y ≤ k) < exp (-E) := by
  by_contra! hB
  obtain ⟨X,Y,_,_,hx,hy,hxy⟩ :=
    close_masks S (fun _ => p) (fun _ => q) hu (fun _ _ => hp) (fun _ _ => hq)
      (fun _ _ => hsep) _ _ hA hB
  have he : j ≤ k + (X \ Y).card :=
    hx.trans ((maximum_loss X Y).trans (Nat.add_le_add_right hy _))
  have he' : (j : ℝ) ≤ (k : ℝ) + ((X \ Y).card : ℝ) := by exact_mod_cast he
  linarith

end
end RandomGrid.Coupling
