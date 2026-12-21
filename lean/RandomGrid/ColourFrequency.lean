import RandomGrid.Marked

/-! Exact colour frequencies in the exchangeable next-site laws. -/
namespace RandomGrid.Tagged
open Finset Real
noncomputable section
variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {k : ℕ}

namespace PrefixLaw
variable (L : PrefixLaw s k)

theorem list_sum (f : ι → ℝ) (i : ℕ) (hi : i ≤ k) :
    L.expect i (fun a => (a.map f).sum) = i * ∑ x ∈ s, L.mass [x] * f x := by
  induction i with
  | zero => simp [expect,words]
  | succ i ih =>
    have he := L.cost_step hi (fun a => (a.map f).sum)
    simp only [List.map_cons,List.sum_cons,add_sub_cancel_right] at he
    rw [L.expected_linear hi f,ih (by omega)] at he
    rw [Nat.cast_succ,add_mul,one_mul]
    linarith

theorem next_zero {i : ℕ} (hi : i < k) {a : List ι} (ha : a ∈ words s i)
    {x : ι} (hx : x ∈ s) (hz : L.mass [x] = 0) : L.nextProb a x = 0 := by
  rcases (L.nn a).eq_or_lt with h|h
  · rw [nextProb,← h,div_zero]
  have he := L.marginal hi hx
  rw [hz,expect] at he
  have hn (b : List ι) (_ : b ∈ words s i) := mul_nonneg (L.nn b) (L.next_nn b x)
  exact (mul_eq_zero.mp (le_antisymm ((single_le_sum hn ha).trans_eq he) (hn a ha))).resolve_left h.ne'

theorem prior_support (red : ι → Prop) [DecidablePred red] {t N : ℝ} (hN : 0 < N)
    (hr : ∑ x ∈ s, (if red x then L.mass [x] else 0) = t)
    (i : ℕ) (hi : i < k) (a : List ι) (ha : a ∈ words s i)
    (x : ι) (hx : x ∈ s) (hz : prior red t N x = 0) : L.nextProb a x = 0 := by
  apply L.next_zero hi ha hx
  rw [prior] at hz
  have htotal := L.children 0 (Nat.zero_lt_of_lt hi) [] (by simp [words])
  rw [L.root] at htotal
  have hb : (∑ x ∈ s, if red x then 0 else L.mass [x]) = 1-t := by
    rw [← hr,← htotal,← sum_sub_distrib]
    apply sum_congr rfl
    intro y _
    split <;> simp
  apply le_antisymm _ (L.nn _)
  by_cases he : red x
  · rw [if_pos he] at hz
    have ht := (div_eq_zero_iff.mp hz).resolve_right hN.ne'
    rw [ht] at hr
    rw [← hr]
    simpa only [he,if_true] using single_le_sum
      (f := fun y => if red y then L.mass [y] else 0)
      (fun y _ => by dsimp only; split; exact L.nn _; exact le_rfl) hx
  · rw [if_neg he] at hz
    have ht := (div_eq_zero_iff.mp hz).resolve_right hN.ne'
    rw [ht] at hb
    rw [← hb]
    simpa only [he,if_false] using single_le_sum
      (f := fun y => if red y then 0 else L.mass [y])
      (fun y _ => by dsimp only; split; exact le_rfl; exact L.nn _) hx

end PrefixLaw

variable {V : Type*} [DecidableEq V] {D : Finset V} {F : Finset (Finset V)}
    {q : ℝ} {r : ℕ}

theorem red_count {C X : Finset V} (hc : C ⊆ X) {a : List (V × Bool)}
    (ha : a ∈ orders (marked C X)) :
    (a.map (fun x => if isRed x then (1:ℝ) else 0)).sum = C.card := by
  have hn := (mem_orders.mp ha).nodup_iff.mpr (nodup_toList _)
  rw [← List.sum_toFinset _ hn,orders_set ha,← sum_filter,recover_red hc,
    sum_const,nsmul_eq_mul,card_image_of_injective _ (label_inj C),mul_one]

theorem red_frequency (hd : ∀ X ∈ F, X ⊆ D) (hk : ∀ X ∈ F, X.card = k)
    (hk' : 0 < k) (hq : 1 < q) (hs : 0 < overlapSum D F r q) :
    let L := (markedData hd hk hq hs).ordered.toPrefix
    ∑ x ∈ alphabet D, (if isRed x then L.mass [x] else 0) = (r:ℝ)/k := by
  let A := markedData hd hk hq hs
  let L := A.ordered.toPrefix
  let f := fun x : V × Bool => if isRed x then (1:ℝ) else 0
  have he : L.expect k (fun a => (a.map f).sum) = r := by
    rw [show L = A.ordered.toPrefix from rfl,SymmetricLaw.expect_eq]
    refine (A.expand_constant _ (fun _ => (r:ℝ)) ?_).trans ?_
    · intro j hj a ha
      have hmem := mem_sigma.mp hj
      exact (red_count (mem_filter.mp hmem.2).2 ha).trans
        (by rw [(mem_powersetCard.mp hmem.1).2])
    · rw [← sum_mul,A.total,one_mul]
  rw [L.list_sum f k le_rfl,mul_comm] at he
  apply (eq_div_iff (by exact_mod_cast hk'.ne' : (k:ℝ) ≠ 0)).mpr
  simpa only [f,mul_ite,mul_one,mul_zero] using he

end
end RandomGrid.Tagged
