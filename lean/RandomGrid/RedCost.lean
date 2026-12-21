import RandomGrid.TraceMass

/-! The erased entropy H(C) + r log k upper bound, on the marked law. -/
namespace RandomGrid.Tagged
open Finset Real
noncomputable section
variable {V : Type*} [DecidableEq V] {D : Finset V} {F : Finset (Finset V)}
    {r k : ℕ} {q : ℝ}

theorem core_positive (hs : 0 < overlapSum D F r q) {C X : Finset V} (hx : X ∈ covers F C) :
    0 < coreLaw D F r q C := by
  have hp : (0:ℝ) < (covers F C).card := by exact_mod_cast card_pos.mpr ⟨X,hx⟩
  exact div_pos (rpow_pos_of_pos hp _) hs

theorem code_lb (hs : 0 < overlapSum D F r q) (k : ℕ) {C X : Finset V}
    (hc : C ∈ D.powersetCard r) (hx : X ∈ covers F C)
    {a : List (V × Bool)} (ha : a ∈ orders (marked C X)) :
    coreLaw D F r q C / (k:ℝ)^r ≤ codeMass D F r k q (trace a) := by
  have ht : trace a ∈ traces F C := mem_biUnion.mpr ⟨X,hx,mem_image_of_mem _ ha⟩
  have he := single_le_sum (fun B (_ : B ∈ D.powersetCard r) => code_term_nn hs k B (trace a)) hc
  rwa [if_pos ht] at he

theorem red_cost (hd : ∀ X ∈ F, X ⊆ D) (hk : ∀ X ∈ F, X.card = k)
    (hk' : 0 < k) (hq : 1 < q) (hs : 0 < overlapSum D F r q) :
    (markedData hd hk hq hs).ordered.toPrefix.redCost isRed ≤
      coreEntropy D F r q + r * log (k:ℝ) := by
  let A := markedData hd hk hq hs
  let L := A.ordered.toPrefix
  let u := codeMass D F r k q
  have hu : ∀ t, 0 ≤ u t := fun t => sum_nonneg fun C _ => code_term_nn hs _ C t
  have hpos (a : List (V × Bool)) (ha : a ∈ words (alphabet D) k) (hp : 0 < L.mass a) :
      0 < u (trace a) := by
    rw [show L = A.ordered.toPrefix from rfl,A.ordered.leaf ha] at hp
    change 0 < A.atom a at hp
    have hm : ∃ j ∈ pairs D F r, a ∈ orders (A.sets j) := by
      by_contra hh
      apply hp.ne'
      exact sum_eq_zero (fun j hj => if_neg (fun ha' => hh ⟨j,hj,ha'⟩))
    obtain ⟨j,hj,hmem⟩ := hm
    obtain ⟨hc,hx⟩ := mem_sigma.mp hj
    exact (div_pos (core_positive hs hx) (by positivity : (0:ℝ)<(k:ℝ)^r)).trans_le
      (code_lb hs k hc hx hmem)
  refine (trace_coding L u hu hpos (kraft hk hk' hs _)).trans ?_
  rw [show L = A.ordered.toPrefix from rfl,SymmetricLaw.expect_eq]
  let g := fun i : Pair V => -log (coreLaw D F r q i.1) + r * log (k:ℝ)
  have hbound : (∑ a ∈ words (alphabet D) k, A.atom a * (-log (u (trace a)))) ≤
      ∑ i ∈ pairs D F r, A.w i * g i := by
    rw [A.expand]
    apply sum_le_sum
    intro i hi
    obtain ⟨hc,hx⟩ := mem_sigma.mp hi
    have he : (∑ _a ∈ orders (A.sets i), A.w i / k.factorial * g i) = A.w i * g i := by
      have hp : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
      rw [sum_const,nsmul_eq_mul,orders_card,A.size i hi,← mul_assoc,mul_div_cancel₀ _ hp.ne']
    refine le_trans ?_ he.le
    apply sum_le_sum
    intro a ha
    apply mul_le_mul_of_nonneg_left _ (div_nonneg (A.nn i hi) (Nat.cast_nonneg _))
    have hp := core_positive hs hx
    have ht : (0:ℝ) < (k:ℝ)^r := by positivity
    have hl := log_le_log (div_pos hp ht) (code_lb hs k hc hx ha)
    rw [log_div hp.ne' ht.ne',log_pow] at hl
    change -log (codeMass D F r k q (trace a)) ≤ -log (coreLaw D F r q i.1) + r * log (k:ℝ)
    linarith
  refine hbound.trans_eq ?_
  unfold g
  simp only [mul_add, sum_add_distrib,← sum_mul,A.total,one_mul]
  congr 1
  unfold pairs
  rw [sum_sigma]
  apply sum_congr rfl
  intro C _
  change (∑ _X ∈ covers F C, pairAtom D F r q C * -log (coreLaw D F r q C)) =
    entropyTerm (coreLaw D F r q C)
  rw [← sum_mul,marginal _ _ _ hq,mul_neg,entropyTerm]

end
end RandomGrid.Tagged
