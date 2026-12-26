import Conflicts

namespace Conditioning
open Finset
variable {α : Type*} [DecidableEq α] (H : Finset (Finset α))

/-- Ordinary sample mass above a threshold. No conditioning on a void event. -/
noncomputable def tailMass (v : Finset α) (q E : Finset α → ℝ) (t : ℝ) :=
  ∑ a ∈ v.powerset, if t < E a then q a else 0

noncomputable def witnessMass (v : Finset α) (q E : Finset α → ℝ) (t : ℝ) (d : Finset α) :=
  ∑ a ∈ fibre H v d, if t < E a then q a else 0

variable {v : Finset α} {q E : Finset α → ℝ}

theorem witness_nonneg (hq : ∀ a ∈ v.powerset, 0 ≤ q a) (t : ℝ) (d : Finset α) :
    0 ≤ witnessMass H v q E t d := by
  apply sum_nonneg
  intro a ha
  split_ifs
  · exact hq a (mem_filter.mp ha).1
  · exact le_rfl

/-- A sample can pay for only one core, even if many cores are exceptional. -/
theorem witness_total (hq : ∀ a ∈ v.powerset, 0 ≤ q a)
    (t : ℝ) (D : Finset (Finset α)) :
    (∑ d ∈ D, witnessMass H v q E t d) ≤ tailMass v q E t := by
  unfold witnessMass fibre tailMass
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro a ha
  rw [sum_ite_eq]
  split_ifs <;> first | exact le_rfl | exact hq a ha

/-- On a very bad void core the unextended sample itself is a witness. -/
theorem self_witness (hq : ∀ a ∈ v.powerset, 0 ≤ q a)
    {s : ℕ} {d : Finset α} (hd : d ∈ voidSets H v s) {t : ℝ} (ht : t < E d) :
    q d ≤ witnessMass H v q E t d := by
  obtain ⟨hv,hc⟩ := mem_filter.mp hd
  have hm : d ∈ fibre H v d :=
    mem_filter.mpr ⟨mem_powerset.mpr (mem_powersetCard.mp hv).1,hc⟩
  unfold witnessMass
  have h := single_le_sum (f := fun a => if t < E a then q a else 0)
    (fun a ha => by dsimp only; split_ifs; exact hq a (mem_filter.mp ha).1; exact le_rfl) hm
  dsimp only at h
  rwa [if_pos ht] at h

/-- A comparison holding on at least half of a fibre transfers its tail. -/
theorem half_witness (hq : ∀ a ∈ v.powerset, 0 ≤ q a)
    {K t : ℝ} (hk : 0 ≤ K) {d : Finset α} (ht : K*t < E d)
    (half : (∑ a ∈ fibre H v d, q a) ≤
      2 * ∑ a ∈ fibre H v d, if E d ≤ K*E a then q a else 0) :
    (∑ a ∈ fibre H v d, q a) ≤ 2 * witnessMass H v q E t d := by
  refine half.trans (mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by norm_num))
  intro a ha
  have hp := hq a (mem_filter.mp ha).1
  split_ifs with h g
  · exact le_rfl
  · exact False.elim ((not_lt_of_ge (h.trans
      (mul_le_mul_of_nonneg_left (le_of_not_gt g) hk))) ht)
  · exact hp
  · exact le_rfl

theorem locate_band (x : ℕ → ℝ) {N : ℕ} {y : ℝ} (lo : x 0 < y) (hi : y ≤ x N) :
    ∃ n ∈ range N, x n < y ∧ y ≤ x (n+1) := by
  induction N with
  | zero => exact False.elim ((not_lt_of_ge hi) lo)
  | succ N ih =>
    by_cases h : y ≤ x N
    · obtain ⟨n,hn,a,b⟩ := ih h
      exact ⟨n, mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hn)),a,b⟩
    · exact ⟨N,mem_range.mpr (Nat.lt_succ_self _),lt_of_not_ge h,hi⟩

/-- Ordinary tail probabilities absorb growth of the density ratios.
The same inequality works when the weights are unnormalized. -/
theorem exceptional_sum (hq : ∀ a ∈ v.powerset, 0 ≤ q a)
    {D : Finset (Finset α)} {s N : ℕ} (hd : D ⊆ voidSets H v s)
    (P E : Finset α → ℝ) (t A : ℕ → ℝ) {K B C : ℝ}
    (hk : 0 ≤ K) (hc : 0 ≤ C) (ha : ∀ n ∈ range N, 0 ≤ A n)
    (endpt : B ≤ K*t N)
    (bad : ∀ d ∈ D, K*t 0 < E d)
    (far : ∀ d ∈ D, B < E d → P d ≤ C*q d)
    (half : ∀ d ∈ D, E d ≤ B → (∑ a ∈ fibre H v d, q a) ≤
      2 * ∑ a ∈ fibre H v d, if E d ≤ K*E a then q a else 0)
    (mid : ∀ n ∈ range N, ∀ d ∈ D, E d ≤ B → K*t n < E d → E d ≤ K*t (n+1) →
      P d ≤ A n * ∑ a ∈ fibre H v d, q a) :
    (∑ d ∈ D, P d) ≤ C * tailMass v q E B +
      ∑ n ∈ range N, 2 * A n * tailMass v q E (t n) := by
  let W := witnessMass H v q E
  have hn : ∀ n ∈ range N, ∀ d, 0 ≤ 2 * A n * W (t n) d :=
    fun n h d => mul_nonneg (mul_nonneg (by norm_num) (ha n h)) (witness_nonneg H hq _ d)
  have bound : ∀ d ∈ D, P d ≤ C * W B d + ∑ n ∈ range N, 2 * A n * W (t n) d := by
    intro d h
    by_cases hB : B < E d
    · refine le_add_of_le_of_nonneg ((far d h hB).trans ?_) (sum_nonneg fun n m => hn n m d)
      exact mul_le_mul_of_nonneg_left (self_witness H hq (hd h) hB) hc
    have hb := le_of_not_gt hB
    obtain ⟨n,m,u,l⟩ := locate_band (fun j => K*t j) (bad d h) (hb.trans endpt)
    refine le_add_of_nonneg_of_le (mul_nonneg hc (witness_nonneg H hq _ _)) ?_
    refine le_trans ?_ (single_le_sum (f := fun j => 2 * A j * W (t j) d)
      (fun j hj => hn j hj d) m)
    have hmid := (mid n m d h hb u l).trans
      (mul_le_mul_of_nonneg_left (half_witness H hq hk u (half d h hb)) (ha n m))
    dsimp only [W]
    linarith
  refine (sum_le_sum bound).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_comm]
  apply add_le_add (mul_le_mul_of_nonneg_left (witness_total H hq _ D) hc)
  apply sum_le_sum
  intro n h
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (witness_total H hq _ D) (mul_nonneg (by norm_num) (ha n h))

theorem quarter_markov {β : Type*} (S : Finset β) (p l : β → ℝ) (b : ℝ)
    (hp : ∀ a ∈ S, 0 ≤ p a) (hl : ∀ a ∈ S, 0 ≤ l a)
    (hm : 4 * (∑ a ∈ S, l a * p a) ≤ b * ∑ a ∈ S, p a) :
    4 * (∑ a ∈ S, if b < l a then p a else 0) ≤ ∑ a ∈ S, p a := by
  by_cases h : 4 * (∑ a ∈ S, if b < l a then p a else 0) ≤ ∑ a ∈ S, p a
  · exact h
  exfalso
  have neg : 0 < ∑ a ∈ S, if b < l a then p a else 0 := by
    linarith [sum_nonneg hp]
  have ex : ∃ x ∈ S, 0 < (if b < l x then p x else 0) := by
    by_contra! hn
    exact (not_le.mpr neg) (sum_nonpos hn)
  obtain ⟨x,hx,hpos⟩ := ex
  have hbx : b < l x := by
    by_contra hn
    simp [hn] at hpos
  rw [if_pos hbx] at hpos
  by_cases hb : 0 ≤ b
  · have strict : b * (∑ a ∈ S, if b < l a then p a else 0) < ∑ a ∈ S, l a*p a := by
      rw [mul_sum]
      refine sum_lt_sum ?_ ⟨x,hx,?_⟩
      · intro a ha
        split_ifs with h'
        · exact mul_le_mul_of_nonneg_right h'.le (hp a ha)
        · rw [mul_zero]
          exact mul_nonneg (hl a ha) (hp a ha)
      · rw [if_pos hbx]
        exact mul_lt_mul_of_pos_right hbx hpos
    linarith [mul_le_mul_of_nonneg_left (le_of_not_ge h) hb]
  · have hsum := sum_pos' hp ⟨x,hx,hpos⟩
    have nonneg := sum_nonneg (s := S) (f := fun a => l a*p a)
      (fun a ha => mul_nonneg (hl a ha) (hp a ha))
    linarith [mul_neg_of_neg_of_pos (lt_of_not_ge hb) hsum]

/-- Two first-moment bounds suffice. Zero thresholds are permitted. -/
theorem half_from_moments {β : Type*} (S : Finset β) (p l r : β → ℝ)
    (b c : ℝ) (ok : β → Prop) [DecidablePred ok]
    (hp : ∀ a ∈ S, 0 ≤ p a) (hl : ∀ a ∈ S, 0 ≤ l a) (hr : ∀ a ∈ S, 0 ≤ r a)
    (hm : 4 * (∑ a ∈ S, l a * p a) ≤ b * ∑ a ∈ S, p a)
    (hn : 4 * (∑ a ∈ S, r a * p a) ≤ c * ∑ a ∈ S, p a)
    (imp : ∀ a ∈ S, l a ≤ b → r a ≤ c → ok a) :
    (∑ a ∈ S, p a) ≤ 2 * ∑ a ∈ S, if ok a then p a else 0 := by
  have cover : (∑ a ∈ S, p a) ≤ ∑ a ∈ S, ((if ok a then p a else 0) +
      (if b < l a then p a else 0) + (if c < r a then p a else 0)) := by
    apply sum_le_sum
    intro a ha
    have h := imp a ha
    split_ifs <;> first | linarith [hp a ha] | exact False.elim (by aesop)
  rw [sum_add_distrib,sum_add_distrib] at cover
  linarith [quarter_markov S p l b hp hl hm, quarter_markov S p r c hp hr hn]

noncomputable def deviation (B d : Finset α → ℝ) (μ : ℝ) (x : Finset α) :=
  |B x - μ| + μ*d x

/-- The local parameter d can increase. Only its positive loss is charged. -/
theorem deviation_half (hq : ∀ a ∈ v.powerset, 0 ≤ q a)
    (B d : Finset α → ℝ) (μ : ℝ) (x : Finset α) (hμ : 0 ≤ μ)
    (hb : B x ≤ 2*μ) (hd : 0 ≤ d x)
    (hm : (∑ a ∈ fibre H v x, |B x - B a| * q a) ≤
      B x * d x * ∑ a ∈ fibre H v x, q a)
    (hn : 8 * (∑ a ∈ fibre H v x, max (d x - d a) 0 * q a) ≤
      d x * ∑ a ∈ fibre H v x, q a) :
    (∑ a ∈ fibre H v x, q a) ≤ 2 * ∑ a ∈ fibre H v x,
      if deviation B d μ x ≤ 18*deviation B d μ a then q a else 0 := by
  apply half_from_moments (fibre H v x) q (fun a => |B x - B a|)
    (fun a => max (d x - d a) 0) (4*B x*d x) (d x/2)
  · exact fun a ha => hq a (mem_filter.mp ha).1
  · exact fun _ _ => abs_nonneg _
  · exact fun _ _ => le_max_right _ _
  · linarith
  · linarith
  · intro a _ hl hr
    have dd : d x ≤ 2*d a := by linarith [le_trans (le_max_left _ _) hr]
    have tri := abs_sub_le (B x) (B a) μ
    unfold deviation
    linarith [mul_le_mul_of_nonneg_right hb hd, mul_le_mul_of_nonneg_left dd hμ,
      abs_nonneg (B a - μ)]

theorem geometric_cost (N : ℕ) {A T r : ℝ} (ha : 0 ≤ A) (ht : 0 ≤ T)
    (hr : 0 ≤ r) (hs : r < 1) (f : ℕ → ℝ)
    (hf : ∀ n ∈ range N, f n ≤ 2*A*T*r^n) :
    (∑ n ∈ range N, f n) ≤ 2*A*T/(1-r) := by
  refine (sum_le_sum hf).trans ?_
  apply (le_div_iff₀ (sub_pos.mpr hs)).mpr
  have eq : (∑ n ∈ range N, 2*A*T*r^n)*(1-r) = 2*A*T*(1-r^N) := by
    clear hf
    induction N with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, add_mul, ih, pow_succ]
      ring
  rw [eq]
  linarith [show 0 ≤ 2*A*T*r^N by positivity]

/-! The final criterion uses unnormalized costs. In particular the
fixed-size change of measure and the target level mass belong in A and C. -/
theorem budget_from_tails (hq : ∀ a ∈ v.powerset, 0 ≤ q a)
    {s i N : ℕ} {z w e μ b C M T r : ℝ} (B d : Finset α → ℝ) (t A : ℕ → ℝ)
    (hz : 0 < z) (hw : 0 ≤ w) (he : 0 ≤ e) (hμ : 0 ≤ μ)
    (hc : 0 ≤ C) (ha : ∀ n ∈ range N, 0 ≤ A n)
    (endpt : b ≤ 18*t N)
    (hm : 0 ≤ M) (ht : 0 ≤ T) (hr : 0 ≤ r) (hs : r < 1)
    (decay : ∀ n ∈ range N, A n * tailMass v q (deviation B d μ) (t n) ≤ M*T*r^n)
    (cost : C * tailMass v q (deviation B d μ) b + 2*M*T/(1-r) ≤ e*w)
    (up : ∀ x ∈ voidSets H v s, deviation B d μ x ≤ 18*t 0 →
      freeMass H v s i x ≤ (1+e)*target v s z w x)
    (low : ∀ x ∈ voidSets H v s, deviation B d μ x ≤ 18*t 0 →
      (1-e)*target v s z w x + lossMass H v s i x ≤ freeMass H v s i x)
    (far : ∀ x ∈ voidSets H v s, 18*t 0 < deviation B d μ x → b < deviation B d μ x →
      freeMass H v s i x + target v s z w x ≤ C*q x)
    (moments : ∀ x ∈ voidSets H v s, 18*t 0 < deviation B d μ x → deviation B d μ x ≤ b →
      B x ≤ 2*μ ∧ 0 ≤ d x ∧
      (∑ a ∈ fibre H v x, |B x - B a| * q a) ≤ B x*d x * ∑ a ∈ fibre H v x, q a ∧
      8 * (∑ a ∈ fibre H v x, max (d x - d a) 0 * q a) ≤ d x * ∑ a ∈ fibre H v x, q a)
    (mid : ∀ n ∈ range N, ∀ x ∈ voidSets H v s, deviation B d μ x ≤ b →
      18*t n < deviation B d μ x → deviation B d μ x ≤ 18*t (n+1) →
      freeMass H v s i x + target v s z w x ≤ A n * ∑ a ∈ fibre H v x, q a) :
    Budget H v s i z w e := by
  apply budget_of_good_cores H (fun x => deviation B d μ x ≤ 18*t 0) hz hw he up low
  refine le_trans (exceptional_sum H hq (filter_subset _ _) _ (deviation B d μ) t A
    (by norm_num : (0 : ℝ) ≤ 18) hc ha endpt ?_ ?_ ?_ ?_) ?_
  · exact fun _ hx => lt_of_not_ge (mem_filter.mp hx).2
  · exact fun x hx => far x (mem_filter.mp hx).1 (lt_of_not_ge (mem_filter.mp hx).2)
  · intro x hx h
    obtain ⟨hb,hd,hu,hv⟩ := moments x (mem_filter.mp hx).1 (lt_of_not_ge (mem_filter.mp hx).2) h
    exact deviation_half H hq B d μ x hμ hb hd hu hv
  · exact fun n hn x hx => mid n hn x (mem_filter.mp hx).1
  · refine le_trans (add_le_add le_rfl (geometric_cost N hm ht hr hs _ ?_)) cost
    intro n hn
    linarith [decay n hn]

section Survival
variable {β γ : Type*}

/-- Charge the loss of each term to at least one unavailable site in
its support. No independence among the site failures is needed. -/
theorem support_loss (S : Finset β) (p : β → ℝ) (lost : β → ℝ)
    (J : Finset γ) (weight : γ → ℝ) (support : γ → Finset α)
    (missing : β → Finset α) (r : ℕ) (δ : ℝ)
    (hp : ∀ a ∈ S, 0 ≤ p a) (hw : ∀ j ∈ J, 0 ≤ weight j) (hδ : 0 ≤ δ)
    (rank : ∀ j ∈ J, (support j).card ≤ r)
    (site : ∀ j ∈ J, ∀ x ∈ support j,
      (∑ a ∈ S, if x ∈ missing a then p a else 0) ≤ δ * ∑ a ∈ S, p a)
    (charge : ∀ a ∈ S, lost a ≤ ∑ j ∈ J, weight j *
      (∑ x ∈ support j, if x ∈ missing a then (1 : ℝ) else 0)) :
    (∑ a ∈ S, lost a * p a) ≤ (∑ j ∈ J, weight j) * r * δ * ∑ a ∈ S, p a := by
  have h := sum_le_sum (s := S) (fun a ha =>
    mul_le_mul_of_nonneg_right (charge a ha) (hp a ha))
  refine h.trans ?_
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_le_sum
  intro j hj
  simp only [mul_assoc, ← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hw j hj)
  simp only [sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  refine (sum_le_sum (site j hj)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast rank j hj)
    (mul_nonneg hδ (sum_nonneg hp))

end Survival

/-- The first deviation moment follows from individual site losses
under the actual distribution on the fibre. -/
theorem availability_moment
    (x : Finset α) {w δ : ℝ} (hw : 0 ≤ w)
    (site : ∀ y ∈ available H v x,
      (∑ a ∈ fibre H v x, if y ∈ available H v x \ available H v a then q a else 0)
        ≤ δ * ∑ a ∈ fibre H v x, q a) :
    (∑ a ∈ fibre H v x, |w*(available H v x).card - w*(available H v a).card| * q a) ≤
      w*(available H v x).card * δ * ∑ a ∈ fibre H v x, q a := by
  have h := sum_le_sum site
  rw [sum_comm, sum_const, nsmul_eq_mul] at h
  have p := mul_le_mul_of_nonneg_left h hw
  rw [mul_assoc, mul_assoc]
  refine le_trans ?_ p
  rw [mul_sum]
  apply sum_le_sum
  intro a ha
  have sub : x ⊆ a := by
    rw [← (mem_filter.mp ha).2]
    exact core_sub H a
  have mono := available_anti H v sub
  have hc : ((available H v x).card : ℝ) =
      ((available H v x \ available H v a).card : ℝ) + (available H v a).card := by
    exact_mod_cast (card_sdiff_add_card_eq_card mono).symm
  have eq : (available H v x).filter (fun y => y ∈ available H v x \ available H v a) =
      available H v x \ available H v a := by
    ext y
    rw [mem_filter]
    exact ⟨And.right, fun h => ⟨(mem_sdiff.mp h).1,h⟩⟩
  rw [← sum_filter, eq, sum_const, nsmul_eq_mul, hc, mul_add, add_sub_cancel_right,
    abs_of_nonneg (by positivity)]
  exact le_of_eq (mul_assoc _ _ _)

end Conditioning
