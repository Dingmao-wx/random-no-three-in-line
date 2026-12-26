import GoodCore
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.Order

namespace Conditioning
open Finset
variable {α : Type*} [DecidableEq α] (H : Finset (Finset α))
variable {v : Finset α} {s T m R : ℕ} {p μ e : ℝ}

theorem poisson_total (μ : ℝ) : HasSum (poissonMass μ) 1 := by
  have h := (NormedSpace.expSeries_div_hasSum_exp ℝ μ).mul_left (Real.exp (-μ))
  rw [← Real.exp_eq_exp_ℝ,← Real.exp_add,neg_add_cancel,Real.exp_zero] at h
  exact h

theorem poisson_first (μ : ℝ) :
    HasSum (fun k : ℕ => (k : ℝ)*poissonMass μ k) μ := by
  rw [← hasSum_nat_add_iff' 1, sum_range_one,Nat.cast_zero,zero_mul,sub_zero]
  have h := (poisson_total μ).mul_left μ
  rw [mul_one] at h
  apply h.congr_fun
  intro n
  unfold poissonMass
  rw [Nat.factorial_succ,pow_succ,Nat.cast_mul]
  field_simp
  ring

theorem poisson_window (hm : 0 ≤ μ) (ht : μ ≤ (T+1 : ℝ)*e) :
    1-e ≤ (∑ k ∈ range (T+1), poissonMass μ k) ∧
    (∑ k ∈ range (T+1), poissonMass μ k) ≤ 1 := by
  have hp : ∀ k, 0 ≤ poissonMass μ k := by intro k; unfold poissonMass; positivity
  have tail := (hasSum_nat_add_iff' (T+1)).mpr (poisson_total μ)
  have moment := (hasSum_nat_add_iff' (T+1)).mpr (poisson_first μ)
  have h := tail.mul_left (T+1 : ℝ)
  have bound := hasSum_le (f := fun k => (T+1 : ℝ)*poissonMass μ (k+(T+1)))
    (fun k => mul_le_mul_of_nonneg_right
      (by exact_mod_cast (Nat.le_add_left (T+1) k) : (T+1 : ℝ) ≤ ↑(k+(T+1))) (hp _)) h moment
  have nonneg : 0 ≤ ∑ k ∈ range (T+1), (k : ℝ)*poissonMass μ k :=
    sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (hp k)
  constructor
  · apply le_of_mul_le_mul_left _ (by positivity : 0 < (T+1 : ℝ))
    linarith
  · exact sum_le_hasSum _ (fun k _ => hp k) (poisson_total μ)

/-- Delete a marked isolate. The remaining set need not itself be void. -/
theorem marked_sum (v : Finset α) (s : ℕ) (f : Finset α → ℝ) :
    (∑ a ∈ v.powersetCard (s+1), ((iso H a).card : ℝ)*f a) =
      ∑ d ∈ v.powersetCard s, ∑ x ∈ available H v d, f (insert x d) := by
  have eq : ∀ a, ((iso H a).card : ℝ)*f a = ∑ _x ∈ iso H a, f a := by
    intro a
    rw [sum_const,nsmul_eq_mul]
  simp_rw [eq]
  rw [sum_sigma',sum_sigma']
  symm
  refine sum_bij (fun u _ => ⟨insert u.2 u.1,u.2⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨d,x⟩ h
    obtain ⟨hd,hx⟩ := mem_sigma.mp h
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hd
    obtain ⟨hx,hi⟩ := mem_filter.mp hx
    obtain ⟨hv,hn⟩ := mem_sdiff.mp hx
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hv hs,by
      rw [card_insert_of_not_mem hn,hc]⟩,hi⟩
  · rintro ⟨d,x⟩ h ⟨b,y⟩ g he
    have hx := (mem_sdiff.mp (mem_filter.mp (mem_sigma.mp h).2).1).2
    have hy := (mem_sdiff.mp (mem_filter.mp (mem_sigma.mp g).2).1).2
    have xy : x = y := congrArg (fun u : Σ _ : Finset α, α => u.2) he
    cases xy
    have eq : insert x d = insert x b := congrArg Sigma.fst he
    have db : d = b := by simpa [hx,hy] using congrArg (fun a : Finset α => a.erase x) eq
    rw [db]
  · rintro ⟨a,x⟩ h
    obtain ⟨ha,hx⟩ := mem_sigma.mp h
    obtain ⟨hv,hc⟩ := mem_powersetCard.mp ha
    have hm : x ∈ a := (mem_sdiff.mp hx).1
    have he := card_erase_add_one hm
    refine ⟨⟨a.erase x,x⟩,mem_sigma.mpr ⟨mem_powersetCard.mpr
      ⟨(erase_subset _ _).trans hv,Nat.add_right_cancel (he.trans hc)⟩,mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨hv hm,not_mem_erase _ _⟩,?_⟩⟩,?_⟩
    · rw [insert_erase hm]; exact hx
    · simp [insert_erase hm]

omit [DecidableEq α] in
theorem size_weight_sum (v : Finset α) (s : ℕ) (p : ℝ) :
    (∑ a ∈ v.powersetCard s, bernWeight v p a) = sizeMass v p s := by
  unfold sizeMass
  rw [← card_powersetCard,← nsmul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro a ha
  rw [bernWeight,(mem_powersetCard.mp ha).2]

theorem weighted_deletion (v : Finset α) (s : ℕ) (hp : p < 1) :
    (∑ a ∈ v.powersetCard (s+1), ((iso H a).card : ℝ)*bernWeight v p a) =
      ∑ d ∈ v.powersetCard s, activity H v (p/(1-p)) d * bernWeight v p d := by
  rw [marked_sum]
  apply sum_congr rfl
  intro d hd
  unfold activity
  rw [mul_comm (p/(1-p)),mul_assoc,← nsmul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro x hx
  obtain ⟨hv,hn⟩ := mem_sdiff.mp (mem_filter.mp hx).1
  have sub := insert_subset hv (mem_powersetCard.mp hd).1
  have hc := card_le_card sub
  rw [card_insert_of_not_mem hn] at hc
  have hh := (sub_pos.mpr hp).ne'
  unfold bernWeight
  rw [card_insert_of_not_mem hn,show v.card-d.card = v.card-(d.card+1)+1 by omega,
    pow_succ,pow_succ]
  field_simp
  ring

theorem weighted_layer (v : Finset α) (s : ℕ) (p : ℝ) (k : ℕ) :
    levelProb H v s k * sizeMass v p s =
      ∑ a ∈ v.powersetCard s, if (iso H a).card = k then bernWeight v p a else 0 := by
  rw [← sum_filter]
  unfold levelProb sizeMass
  by_cases h : s ≤ v.card
  · have hn : (v.card.choose s : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos h).ne'
    rw [← mul_assoc,div_mul_cancel₀ _ hn,← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro a ha
    rw [bernWeight,(mem_powersetCard.mp (mem_filter.mp ha).1).2]
  · simp [powersetCard_eq_empty.mpr (lt_of_not_ge h)]

theorem weighted_markov (v : Finset α) (s T : ℕ) (hp : 0 ≤ p) (hp' : p < 1) :
    ((T : ℝ)+1) * (sizeMass v p (s+1) -
      (∑ k ∈ range (T+1), levelProb H v (s+1) k) * sizeMass v p (s+1)) ≤
      ∑ d ∈ v.powersetCard s, activity H v (p/(1-p)) d * bernWeight v p d := by
  rw [← weighted_deletion H v s hp',sum_mul]
  simp_rw [weighted_layer]
  rw [← size_weight_sum, sum_comm (s := range (T+1)),← sum_sub_distrib,mul_sum]
  apply sum_le_sum
  intro a ha
  have hn := sub_pos.mpr hp'
  have hq : 0 ≤ bernWeight v p a := by unfold bernWeight; positivity
  simp only [sum_ite_eq,mem_range]
  split_ifs with h
  · rw [sub_self,mul_zero]
    exact mul_nonneg (Nat.cast_nonneg _) hq
  · rw [sub_zero]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_of_not_gt h) hq

theorem activity_tail (hv : v.Nonempty) (s : ℕ) (hp : 0 ≤ p) (hp' : p < 1)
    (hm : 0 ≤ μ) {b : ℝ} (hb : b ≤ μ) :
    (∑ d ∈ v.powersetCard s, activity H v (p/(1-p)) d * bernWeight v p d) ≤
      2*μ * sizeMass v p s + (v.card : ℝ)*(p/(1-p))*ordinaryTail H v hv p μ b := by
  let w := p/(1-p)
  let E := deviation (activity H v w) (peak H v hv w) μ
  let f := fun a => if b < E a then bernWeight v p a else 0
  have hn := sub_pos.mpr hp'
  have hw : 0 ≤ w := div_nonneg hp hn.le
  have hq : ∀ a : Finset α, 0 ≤ bernWeight v p a := by
    intro a
    unfold bernWeight
    positivity
  have hf : ∀ a, 0 ≤ f a := by
    intro a
    unfold f
    split_ifs; exact hq a; exact le_rfl
  have sub : v.powersetCard s ⊆ v.powerset :=
    fun _ ha => mem_powerset.mpr (mem_powersetCard.mp ha).1
  have tail : (∑ a ∈ v.powersetCard s, f a) ≤ ordinaryTail H v hv p μ b :=
    sum_le_sum_of_subset_of_nonneg sub (fun a _ _ => hf a)
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left tail (by positivity)))
  rw [← size_weight_sum,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro d _
  by_cases h : b < E d
  · have ha : activity H v w d ≤ (v.card : ℝ)*w := by
      unfold activity
      rw [mul_comm]
      have hsub : available H v d ⊆ v := (filter_subset _ _).trans sdiff_subset
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hsub) hw
    rw [show f d = bernWeight v p d from if_pos h]
    exact le_add_of_nonneg_of_le (mul_nonneg (by positivity) (hq d))
      (mul_le_mul_of_nonneg_right ha (hq d))
  · have ha : activity H v w d ≤ 2*μ := by
      unfold E deviation at h
      linarith [le_abs_self (activity H v w d - μ),
        mul_nonneg hm (peak_nonneg H (d := d) hv hw)]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right ha (hq d))
      (mul_nonneg (by positivity) (hf d))

theorem observed_from_first_cost (hv : v.Nonempty) (c : Center v p m)
    (hp : p ≤ 1/2) (lo : m ≤ s+R) (hi : s+1 ≤ m+R)
    (small : 2*(R : ℝ)*(R+1) ≤ m)
    (hm : 0 < μ) (he : 0 ≤ e) {b : ℝ} (hb : b ≤ μ)
    (cost : farFactor v.card m 1 p μ * ordinaryTail H v hv p μ b ≤ e*poissonMass μ 1)
    (cut : (4+e)*μ ≤ (T+1 : ℝ)*e) :
    1-e ≤ ∑ k ∈ range (T+1), levelProb H v (s+1) k := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast c.inside
  have hp0 := c.pos
  have hp1 := sub_pos.mpr c.lt
  have hs := (c.mass_bounds (k := s+1) hp (by omega) hi small).1
  have pos : 0 < sizeMass v p (s+1) := lt_of_lt_of_le (by positivity) hs
  have hratio := c.ratio_explicit (k := s) (j := s+1) hp lo (by omega) (by omega) hi small
  have h2 : sizeMass v p s ≤ 2*sizeMass v p (s+1) := by
    apply (div_le_iff₀ pos).mp
    have hr : (R : ℝ)*(R+1)/m ≤ 1/2 := (div_le_iff₀ hm').mpr (by linarith)
    linarith [(abs_le.mp hratio).2]
  have hπ : poissonMass μ 1 ≤ μ := by
    simp only [poissonMass,pow_one,Nat.factorial_one,Nat.cast_one,div_one]
    exact mul_le_of_le_one_left hm.le (Real.exp_le_one_iff.mpr (by linarith))
  have htail : 0 ≤ ordinaryTail H v hv p μ b := by
    unfold ordinaryTail tailMass
    apply sum_nonneg
    intro a _
    split_ifs
    · unfold bernWeight
      positivity
    · exact le_rfl
  have hfar : (v.card : ℝ)*(p/(1-p))*ordinaryTail H v hv p μ b ≤
      e*μ*sizeMass v p (s+1) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by positivity))
    rw [one_div,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    have h := cost.trans (mul_le_mul_of_nonneg_left hπ he)
    simp only [farFactor,Nat.choose_one_right,pow_one,Nat.factorial_one,
      Nat.cast_one,div_one] at h
    linarith [show 0 ≤ μ * Real.sqrt m * ordinaryTail H v hv p μ b by positivity]
  have h := (weighted_markov H v s T hp0.le c.lt).trans
    (activity_tail H hv s hp0.le c.lt hm.le hb)
  apply le_of_mul_le_mul_left _ (show 0 < (T+1 : ℝ)*sizeMass v p (s+1) by positivity)
  linarith [mul_le_mul_of_nonneg_left h2 hm.le, mul_le_mul_of_nonneg_right cut pos.le]

namespace WindowInputs
variable {H} {hv : v.Nonempty} {j r i : ℕ} {A : ℝ}
variable (c : WindowInputs H v hv m R j T r p μ A e)
include c

theorem observed (cut : (4+e)*μ ≤ (T+1 : ℝ)*e) :
    1-e ≤ ∑ k ∈ range (T+1), levelProb H v j k := by
  have h1 := c.start
  have h2 := c.room
  have lo := c.left
  have hi := c.right
  have cost := c.cost 1 h1
  have hn := div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (c.pos 1 h1))
    (sub_pos.mpr c.decayRate).le
  have h := observed_from_first_cost H hv c.center c.sparse
    (s := j-1) (R := R) (by omega) (by omega) c.small c.mean c.error c.far
    (le_trans (le_add_of_nonneg_right hn) cost) cut
  rwa [Nat.sub_add_cancel (show 1 ≤ j by omega)] at h

def complete (cut : (4+e)*μ ≤ (T+1 : ℝ)*e) :
    OrdinaryWindow H v hv m R j T r p μ A e :=
  let h := poisson_window c.mean.le (show μ ≤ (T+1 : ℝ)*e by
    linarith [c.mean,mul_nonneg c.error c.mean.le])
  ⟨c,h.1,h.2,c.observed cut⟩

theorem conclusions (cut : (4+e)*μ ≤ (T+1 : ℝ)*e) (hk : i ≤ T) :
    |voidMass H v j / Real.exp (-μ) - 1| ≤ 8*e ∧
    0 < levelProb H v (j+i) i ∧
    |levelProb H v (j+i) i / poissonMass μ i - 1| ≤ 11*e ∧
    (∑ d ∈ voidSets H v j, |atom H v j i d / levelProb H v (j+i) i -
      1 / ((voidSets H v j).card : ℝ)|) ≤ 6*e :=
  ⟨(c.complete cut).base,(c.complete cut).conditional hk⟩

end WindowInputs

open Filter in
/-- Uniform relative error and conditional convergence at a common final
size. The auxiliary cutoff and the window can depend on the accuracy,
the index and the requested isolate count. -/
theorem uniform_fixed_size {ι : Type*} {l : Filter ι}
    {β : ι → Type*} [∀ n, DecidableEq (β n)]
    (G : ∀ n, Finset (Finset (β n))) (V : ∀ n, Finset (β n))
    (hv : ∀ n, (V n).Nonempty) (m J K : ι → ℕ) (r : ℕ) (P M : ι → ℝ)
    (cert : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in l, ∀ i ≤ K n,
      i ≤ J n ∧ ∃ (R T : ℕ) (A e : ℝ), e ≤ ε ∧ i ≤ T ∧
        (4+e)*M n ≤ (T+1 : ℝ)*e ∧
        Nonempty (WindowInputs (G n) (V n) (hv n) (m n) R (J n-i) T r (P n) (M n) A e)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in l, ∀ i ≤ K n,
      0 < levelProb (G n) (V n) (J n) i ∧
      |levelProb (G n) (V n) (J n) i / poissonMass (M n) i - 1| < ε ∧
      (∑ d ∈ voidSets (G n) (V n) (J n-i),
        |atom (G n) (V n) (J n-i) i d / levelProb (G n) (V n) (J n) i -
          1 / ((voidSets (G n) (V n) (J n-i)).card : ℝ)|) < ε := by
  intro ε hε
  filter_upwards [cert (ε/12) (by positivity)] with n hn
  intro i hi
  obtain ⟨hij,R,T,A,e,he,hT,hcut,⟨c⟩⟩ := hn i hi
  obtain ⟨_,hpos,hrel,htv⟩ := c.conclusions hcut hT
  rw [Nat.sub_add_cancel hij] at hpos hrel htv
  exact ⟨hpos,lt_of_le_of_lt hrel (by linarith),lt_of_le_of_lt htv (by linarith)⟩

end Conditioning
