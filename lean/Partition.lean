import SiteLoss
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Conditioning
open Finset
variable {α : Type*} [DecidableEq α] (H : Finset (Finset α))
variable {v d s a : Finset α} {x : α} {w : ℝ}

/-- The ambient host may be restricted during sequential insertion. -/
noncomputable def partition (v d : Finset α) (w : ℝ) :=
  ∑ a ∈ fibre H v d, w^(a.card-d.card)

noncomputable def cutWeight (s d : Finset α) (w : ℝ) (a : Finset α) :=
  if a ⊆ s then w^(a.card-d.card) else 0

theorem cut_nonneg (hw : 0 ≤ w) : 0 ≤ cutWeight s d w a := by
  unfold cutWeight
  split <;> positivity

theorem cut_erase (hw : 0 ≤ w) : EraseBound H v d (cutWeight s d w) w := by
  intro a ha x hx hxd
  have hs : d ⊆ a.erase x := by
    have h := (mem_filter.mp ha).2
    have sub : d ⊆ a := h ▸ core_sub H a
    exact fun y hy => mem_erase.mpr ⟨fun e => hxd (e ▸ hy),sub hy⟩
  by_cases h : a ⊆ s
  · have he : a.card-d.card = (a.erase x).card-d.card+1 := by
      have := card_le_card hs
      have := card_erase_add_one hx
      omega
    unfold cutWeight
    rw [if_pos h,if_pos ((erase_subset x a).trans h),he,pow_succ']
    exact mul_le_of_le_one_left (by positivity) (by linarith)
  · have hp : 0 ≤ cutWeight s d w (a.erase x) := cut_nonneg hw
    rw [show cutWeight s d w a = 0 by simp [cutWeight,h],mul_zero]
    exact mul_nonneg hw hp

theorem restrict_fibre (hs : s ⊆ v) :
    (fibre H v d).filter (fun a => a ⊆ s) = fibre H s d := by
  ext a
  simp only [fibre,mem_filter,mem_powerset]
  exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨h.1.trans hs,h.2⟩,h.1⟩⟩

theorem cut_sum (hs : s ⊆ v) :
    (∑ a ∈ fibre H v d, cutWeight s d w a) = partition H s d w := by
  unfold cutWeight partition
  rw [← sum_filter, restrict_fibre H hs]

theorem insert_free (ha : a ∈ fibre H s d) (hx : x ∈ available H v a) :
    insert x a ∈ fibre H (insert x s) d := by
  obtain ⟨hv,hc⟩ := mem_filter.mp ha
  refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_insert x (mem_powerset.mp hv)),?_⟩
  have hn := (mem_sdiff.mp (mem_filter.mp hx).2).2
  rw [← hc]
  refine Subset.antisymm ?_ (core_mono H (subset_insert _ _))
  intro y hy
  obtain ⟨_,e,he,hsub,hye⟩ := mem_filter.mp hy
  have ne : x ∉ e := fun h => hn (edge_sub H he hsub h)
  refine edge_sub H he ?_ hye
  intro z hz
  exact (mem_insert.mp (hsub hz)).resolve_left (fun h => ne (h ▸ hz))

theorem partition_step (hx : x ∈ v) (hn : x ∉ s) (hd : x ∉ d) :
    partition H (insert x s) d w = partition H s d w +
      w * ∑ a ∈ (fibre H s d).filter (fun a => x ∈ available H v a), w^(a.card-d.card) := by
  have eq : ((fibre H (insert x s) d).filter fun a => x ∉ a) = fibre H s d := by
    ext a
    simp only [fibre,mem_filter,mem_powerset]
    exact ⟨fun h => ⟨fun y hy => (mem_insert.mp (h.1.1 hy)).resolve_left
      (fun e => h.2 (e ▸ hy)), h.1.2⟩, fun h => ⟨⟨h.1.trans (subset_insert _ _),h.2⟩,
        fun h' => hn (h.1 h')⟩⟩
  unfold partition
  rw [← sum_filter_add_sum_filter_not _ (fun a => x ∈ a), eq,add_comm, mul_sum]
  congr 1
  symm
  refine sum_bij (fun a _ => insert x a) ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨ha,hh⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨insert_free H ha hh,mem_insert_self _ _⟩
  · intro a ha b hb e
    have na := (mem_sdiff.mp (mem_filter.mp (mem_filter.mp ha).2).1).2
    have nb := (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hb).2).1).2
    simpa [na,nb] using congrArg (fun u : Finset α => u.erase x) e
  · intro b hb
    obtain ⟨hb,hxb⟩ := mem_filter.mp hb
    have he := fibre_erase H hb hd
    have sub : b.erase x ⊆ s := fun _ h => (mem_insert.mp
      (mem_powerset.mp (mem_filter.mp hb).1 (mem_erase.mp h).2)).resolve_left (mem_erase.mp h).1
    refine ⟨b.erase x,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr sub,(mem_filter.mp he).2⟩,
      mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx,not_mem_erase _ _⟩,?_⟩⟩,insert_erase hxb⟩
    rw [insert_erase hxb]
    exact mem_sdiff.mpr ⟨hxb,by rw [(mem_filter.mp hb).2]; exact hd⟩
  · intro a ha
    have na := (mem_sdiff.mp (mem_filter.mp (mem_filter.mp ha).2).1).2
    have hc := (mem_filter.mp (mem_filter.mp ha).1).2
    have hl := card_le_card (core_sub H a)
    rw [hc] at hl
    rw [card_insert_of_not_mem na,show a.card+1-d.card = a.card-d.card+1 by omega,pow_succ']

theorem partition_pos (hd : core H d = d) (hs : d ⊆ s) (hw : 0 ≤ w) :
    0 < partition H s d w := by
  refine sum_pos' (fun _ _ => pow_nonneg hw _) ⟨d,mem_filter.mpr
    ⟨mem_powerset.mpr hs,hd⟩,?_⟩
  simp

theorem partition_growth (hs : s ⊆ v) (hx : x ∈ available H v d)
    (hn : x ∉ s) (hw : 0 ≤ w) :
    w * (1-siteRisk H v d x w) * partition H s d w ≤
      partition H (insert x s) d w - partition H s d w ∧
    partition H (insert x s) d w - partition H s d w ≤ w * partition H s d w := by
  obtain ⟨hv,hd⟩ := mem_sdiff.mp (mem_filter.mp hx).1
  rw [partition_step H hv hn hd,add_sub_cancel_left, mul_assoc]
  have h := site_loss H (fun _ _ => cut_nonneg (s := s) (w := w) hw)
    hw (cut_erase H hw) hx
  rw [cut_sum H hs] at h
  have eq : (∑ a ∈ fibre H v d, if x ∈ available H v d \ available H v a then
      cutWeight s d w a else 0) =
      ∑ a ∈ (fibre H s d).filter (fun a => x ∉ available H v a), w^(a.card-d.card) := by
    rw [← restrict_fibre H hs, sum_filter,sum_filter]
    apply sum_congr rfl
    intro a _
    simp only [cutWeight,mem_sdiff,hx,true_and]
    split_ifs <;> rfl
  rw [eq] at h
  have he := sum_filter_add_sum_filter_not (fibre H s d) (fun a => x ∈ available H v a)
    (fun a => w^(a.card-d.card))
  unfold partition at *
  constructor
  · apply mul_le_mul_of_nonneg_left _ hw
    linarith
  · exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => pow_nonneg hw _)) hw

theorem log_growth {u z δ : ℝ} (hu : 0 < u) (hz : 0 < z) (hw : 0 ≤ w)
    (hd : 0 ≤ δ) (mono : u ≤ z) (lo : w*(1-δ)*u ≤ z-u) (hi : z-u ≤ w*u) :
    w*(1-δ-w) ≤ Real.log z - Real.log u ∧ Real.log z - Real.log u ≤ w := by
  have up := Real.log_le_sub_one_of_pos (div_pos hz hu)
  have down := Real.log_le_sub_one_of_pos (div_pos hu hz)
  rw [Real.log_div hz.ne' hu.ne'] at up
  rw [Real.log_div hu.ne' hz.ne'] at down
  have a : z/u ≤ 1+w := (div_le_iff₀ hu).mpr (by linarith)
  have b : u/z ≤ 1-w*(1-δ-w) := by
    apply (div_le_iff₀ hz).mpr
    by_cases h : 0 ≤ w*(1-δ-w)
    · have g := mul_le_mul_of_nonneg_left hi h
      linarith [mul_nonneg (sq_nonneg w) (mul_nonneg hd hu.le),
        mul_nonneg (sq_nonneg w) (mul_nonneg hw hu.le)]
    · linarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hz.le]
  constructor <;> linarith

theorem partition_mono (hs : s ⊆ v) (hw : 0 ≤ w) :
    partition H s d w ≤ partition H v d w := by
  unfold partition
  rw [← restrict_fibre H hs]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => pow_nonneg hw _)

theorem partition_base (hd : core H d = d) : partition H d d w = 1 := by
  have eq : fibre H d d = {d} := by
    ext a
    rw [mem_singleton]
    constructor
    · intro h
      obtain ⟨hs,hc⟩ := mem_filter.mp h
      exact Subset.antisymm (mem_powerset.mp hs) (hc ▸ core_sub H a)
    · rintro rfl
      exact mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hd⟩
  simp [partition,eq]

theorem restricted_log (hd : core H d = d) (hv : d ⊆ v) (hw : 0 ≤ w)
    (hs : s ⊆ available H v d) :
    (∑ x ∈ s, w*(1-siteRisk H v d x w-w)) ≤ Real.log (partition H (d ∪ s) d w) ∧
      Real.log (partition H (d ∪ s) d w) ≤ w*s.card := by
  induction s using Finset.induction_on with
  | empty => simp [partition_base H hd]
  | @insert x s hn ih =>
    obtain ⟨hx,hsub⟩ := insert_subset_iff.mp hs
    obtain ⟨low,high⟩ := ih hsub
    have hxd := (mem_sdiff.mp (mem_filter.mp hx).1).2
    have sub : d ∪ s ⊆ v := union_subset hv (hsub.trans ((filter_subset _ _).trans sdiff_subset))
    have hne : x ∉ d ∪ s := by simp [hxd,hn]
    obtain ⟨lo,hi⟩ := partition_growth H sub hx hne hw
    have hu := partition_pos H hd (subset_union_left (s₂ := s)) hw
    have mono := partition_mono H (d := d) (subset_insert x (d ∪ s)) hw
    have hr : 0 ≤ siteRisk H v d x w :=
      add_nonneg hw (sum_nonneg fun _ _ => pow_nonneg hw _)
    obtain ⟨a,b⟩ := log_growth hu (hu.trans_le mono) hw hr mono lo hi
    rw [show d ∪ insert x s = insert x (d ∪ s) by ext; simp [or_left_comm,or_assoc],
      sum_insert hn,card_insert_of_not_mem hn,Nat.cast_add,Nat.cast_one]
    constructor <;> linarith

theorem partition_log (hd : core H d = d) (hv : d ⊆ v) (hw : 0 ≤ w) :
    (∑ x ∈ available H v d, w*(1-siteRisk H v d x w-w)) ≤ Real.log (partition H v d w) ∧
      Real.log (partition H v d w) ≤ activity H v w d := by
  have eq : fibre H v d = fibre H (d ∪ available H v d) d := by
    rw [← restrict_fibre H (show d ∪ available H v d ⊆ v from
      union_subset hv ((filter_subset _ _).trans sdiff_subset))]
    symm
    apply filter_true_of_mem
    intro a ha x h
    by_cases hx : x ∈ d
    · exact mem_union_left _ hx
    · exact mem_union_right _ (outside_available H ha h hx)
  have he : partition H v d w = partition H (d ∪ available H v d) d w := by
    unfold partition
    rw [eq]
  rw [he]
  exact restricted_log H hd hv hw Subset.rfl

theorem log_peak (hd : core H d = d) (hv : d ⊆ v) (hne : v.Nonempty) (hw : 0 ≤ w) :
    activity H v w d * (1-2*peak H v hne w d) ≤ Real.log (partition H v d w) := by
  refine le_trans ?_ (partition_log H hd hv hw).1
  have eq : activity H v w d * (1-2*peak H v hne w d) =
      ∑ _x ∈ available H v d, w*(1-2*peak H v hne w d) := by
    rw [sum_const,nsmul_eq_mul,activity]
    ring
  rw [eq]
  apply sum_le_sum
  intro x hx
  have h : siteRisk H v d x w ≤ peak H v hne w d :=
    site_peak H hne (mem_sdiff.mp (mem_filter.mp hx).1).1
  have h' : w ≤ siteRisk H v d x w :=
    le_add_of_nonneg_right (sum_nonneg fun _ _ => pow_nonneg hw _)
  exact mul_le_mul_of_nonneg_left (by linarith) hw

theorem fibre_density (v d : Finset α) {p : ℝ} (hp : p < 1) :
    (∑ a ∈ fibre H v d, bernWeight v p a) =
      bernWeight v p d * partition H v d (p/(1-p)) := by
  unfold partition
  rw [mul_sum]
  apply sum_congr rfl
  intro a ha
  obtain ⟨hs,hc⟩ := mem_filter.mp ha
  have h1 := card_le_card (mem_powerset.mp hs)
  have h2 := card_le_card (core_sub H a)
  rw [hc] at h2
  have n := (sub_pos.mpr hp).ne'
  have e1 : v.card-d.card = v.card-a.card+(a.card-d.card) := by omega
  have e2 : p^a.card = p^d.card * p^(a.card-d.card) := by
    rw [← pow_add, Nat.add_sub_of_le h2]
  unfold bernWeight
  rw [e1,e2,pow_add,div_pow]
  field_simp
  ring

theorem density_cost (hd : core H d = d) (hv : d ⊆ v) (hne : v.Nonempty)
    {p μ : ℝ} (hp : 0 ≤ p) (hp' : p < 1) (hw : w = p/(1-p))
    (hb : activity H v w d ≤ 2*μ) :
    Real.exp μ * bernWeight v p d ≤
      Real.exp (4 * deviation (activity H v w) (peak H v hne w) μ d) *
      ∑ a ∈ fibre H v d, bernWeight v p a := by
  have hn := sub_pos.mpr hp'
  have h : 0 ≤ w := hw.symm ▸ div_nonneg hp hn.le
  have ht : 0 ≤ peak H v hne w d := peak_nonneg H hne h
  have he : μ ≤ 4 * deviation (activity H v w) (peak H v hne w) μ d +
      Real.log (partition H v d w) := by
    unfold deviation
    linarith [log_peak H hd hv hne h, mul_le_mul_of_nonneg_right hb ht,
      neg_le_abs (activity H v w d - μ), abs_nonneg (activity H v w d - μ)]
  have hl := Real.exp_le_exp.mpr he
  rw [Real.exp_add,Real.exp_log (partition_pos H hd hv h)] at hl
  rw [fibre_density H v d hp',← hw,mul_comm (bernWeight v p d),← mul_assoc]
  exact mul_le_mul_of_nonneg_right hl (by unfold bernWeight; positivity)

noncomputable def sizeMass (v : Finset α) (p : ℝ) (s : ℕ) :=
  (v.card.choose s : ℝ) * (p^s * (1-p)^(v.card-s))

noncomputable def poissonMass (μ : ℝ) (i : ℕ) :=
  Real.exp (-μ) * (μ^i / (i.factorial : ℝ))

theorem free_change {s i : ℕ} {p : ℝ} (hd : d.card = s) (hi : s+i ≤ v.card) (hp : p < 1) :
    freeMass H v s i d * sizeMass v p (s+i) =
    ((available H v d).card.choose i : ℝ) * (p/(1-p))^i * bernWeight v p d := by
  have hn : (v.card.choose (s+i) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hi).ne'
  have h := (sub_pos.mpr hp).ne'
  unfold freeMass sizeMass bernWeight
  rw [hd,show v.card-s = v.card-(s+i)+i by omega, pow_add,pow_add,div_pow]
  field_simp
  ring

omit [DecidableEq α] in
theorem target_change {s i : ℕ} {p μ : ℝ} (hd : d.card = s) (hi : s ≤ v.card) :
    target v s (Real.exp (-μ)) (poissonMass μ i) d * sizeMass v p s =
      μ^i / (i.factorial : ℝ) * bernWeight v p d := by
  have hn : (v.card.choose s : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hi).ne'
  unfold target sizeMass poissonMass bernWeight
  rw [hd]
  field_simp
  ring

theorem unrestricted_ratio (U i : ℕ) {μ A : ℝ} (hw : 0 ≤ w) (hm : 0 < μ)
    (hi : (i : ℝ) ≤ A*μ) :
    (U.choose i : ℝ) * w^i ≤ Real.exp (A * |w*U-μ|) * (μ^i / (i.factorial : ℝ)) := by
  have h1 : (i.factorial : ℝ) * U.choose i ≤ (U : ℝ)^i := by
    exact_mod_cast (show i.factorial * U.choose i ≤ U^i by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow _ _)
  have h2 : w*U ≤ Real.exp (|w*U-μ|/μ)*μ := by
    have h := Real.add_one_le_exp (|w*U-μ|/μ)
    have hh := mul_le_mul_of_nonneg_right h hm.le
    rw [add_mul,div_mul_cancel₀ _ hm.ne'] at hh
    linarith [le_abs_self (w*U-μ)]
  have h3 := pow_le_pow_left₀ (by positivity) h2 i
  rw [mul_pow,mul_pow,← Real.exp_nat_mul] at h3
  have h4 : (i : ℝ) * (|w*U-μ|/μ) ≤ A*|w*U-μ| := by
    rw [← mul_div_assoc,div_le_iff₀ hm]
    linarith [mul_le_mul_of_nonneg_right hi (abs_nonneg (w*U-μ))]
  rw [← mul_div_assoc,le_div_iff₀ (by exact_mod_cast Nat.factorial_pos i)]
  linarith [mul_le_mul_of_nonneg_right h1 (pow_nonneg hw i),
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h4) (pow_nonneg hm.le i)]

theorem mid_density {s i : ℕ} {p μ A b L : ℝ} (hne : v.Nonempty)
    (hd : d ∈ voidSets H v s) (hi : s+i ≤ v.card)
    (hp : 0 ≤ p) (hp' : p < 1) (hw : w = p/(1-p))
    (hm : 0 < μ) (ha : 0 ≤ A) (hk : (i : ℝ) ≤ A*μ)
    (hb : activity H v w d ≤ 2*μ)
    (he : deviation (activity H v w) (peak H v hne w) μ d ≤ b)
    (hl : 0 < L) (hs : L ≤ sizeMass v p s) (ht : L ≤ sizeMass v p (s+i)) :
    freeMass H v s i d + target v s (Real.exp (-μ)) (poissonMass μ i) d ≤
      (2 * Real.exp ((A+4)*b) * poissonMass μ i / L) *
        ∑ a ∈ fibre H v d, bernWeight v p a := by
  obtain ⟨hd,hc⟩ := mem_filter.mp hd
  obtain ⟨hv,hj⟩ := mem_powersetCard.mp hd
  have hn := sub_pos.mpr hp'
  have hw' : 0 ≤ w := hw.symm ▸ div_nonneg hp hn.le
  have hq : 0 ≤ bernWeight v p d := by unfold bernWeight; positivity
  have hdv := density_cost H hc hv hne hp hp' hw hb
  have hsum : 0 ≤ ∑ a ∈ fibre H v d, bernWeight v p a :=
    sum_nonneg (fun _ _ => by unfold bernWeight; positivity)
  have hden := hdv.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (show 4 * deviation (activity H v w) (peak H v hne w) μ d ≤ 4*b
      by linarith)) hsum)
  have hdiff : |w*(available H v d).card-μ| ≤ b := by
    unfold deviation activity at he
    exact le_trans (le_add_of_nonneg_right
      (mul_nonneg hm.le (peak_nonneg H hne hw'))) he
  have hpow := (unrestricted_ratio (available H v d).card i hw' hm hk).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hdiff ha)) (by positivity))
  have hf := mul_le_mul_of_nonneg_left ht
    (show 0 ≤ freeMass H v s i d by unfold freeMass; positivity)
  rw [free_change H hj hi hp', ← hw] at hf
  have htarg := mul_le_mul_of_nonneg_left hs
    (show 0 ≤ target v s (Real.exp (-μ)) (poissonMass μ i) d by
      unfold target poissonMass; positivity)
  rw [target_change hj (by omega)] at htarg
  have h1 : 1 ≤ Real.exp (A*b) :=
    Real.one_le_exp (by exact mul_nonneg ha ((abs_nonneg _).trans hdiff))
  have h2 := mul_le_mul_of_nonneg_right hpow hq
  have h3 := mul_le_mul_of_nonneg_right h1
    (show 0 ≤ μ^i / (i.factorial : ℝ) * bernWeight v p d by positivity)
  have main := mul_le_mul_of_nonneg_left hden
    (show 0 ≤ Real.exp (A*b) * poissonMass μ i by unfold poissonMass; positivity)
  have id : poissonMass μ i * Real.exp μ = μ^i / (i.factorial : ℝ) := by
    unfold poissonMass
    rw [mul_right_comm,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]
  rw [div_mul_eq_mul_div,le_div_iff₀ hl,add_mul A,Real.exp_add]
  have main' : Real.exp (A*b) * (μ^i / (i.factorial : ℝ)) * bernWeight v p d ≤
      Real.exp (A*b) * poissonMass μ i * (Real.exp (4*b) *
        ∑ a ∈ fibre H v d, bernWeight v p a) := by
    rw [← id]
    convert main using 1
    ring
  linarith

theorem far_density {s i : ℕ} {p μ L : ℝ} (hd : d.card = s) (hi : s+i ≤ v.card)
    (hp : 0 ≤ p) (hp' : p < 1) (hm : 0 ≤ μ)
    (hl : 0 < L) (hs : L ≤ sizeMass v p s) (ht : L ≤ sizeMass v p (s+i)) :
    freeMass H v s i d + target v s (Real.exp (-μ)) (poissonMass μ i) d ≤
      (((v.card.choose i : ℝ) * (p/(1-p))^i + μ^i/(i.factorial : ℝ)) / L) *
        bernWeight v p d := by
  have hn := sub_pos.mpr hp'
  have hq : 0 ≤ bernWeight v p d := by unfold bernWeight; positivity
  have hf := mul_le_mul_of_nonneg_left ht
    (show 0 ≤ freeMass H v s i d by unfold freeMass; positivity)
  rw [free_change H hd hi hp'] at hf
  have htar := mul_le_mul_of_nonneg_left hs
    (show 0 ≤ target v s (Real.exp (-μ)) (poissonMass μ i) d by
      unfold target poissonMass; positivity)
  rw [target_change hd (by omega)] at htar
  have sub : available H v d ⊆ v := (filter_subset _ _).trans sdiff_subset
  have hc : ((available H v d).card.choose i : ℝ) ≤ v.card.choose i := by
    exact_mod_cast Nat.choose_le_choose i (card_le_card sub)
  rw [div_mul_eq_mul_div,le_div_iff₀ hl,add_mul,add_mul]
  exact add_le_add (hf.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (by positivity)) hq)) htar

end Conditioning
