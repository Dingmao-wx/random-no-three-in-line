import Exceptional

namespace Conditioning
open Finset
variable {α : Type*} [DecidableEq α] (H : Finset (Finset α))
variable {v d a t : Finset α} {x : α} {p : ℝ} {q : Finset α → ℝ}

theorem fibre_erase (ha : a ∈ fibre H v d) (hx : x ∉ d) :
    a.erase x ∈ fibre H v d := by
  obtain ⟨hv,hc⟩ := mem_filter.mp ha
  have sub : d ⊆ a := hc ▸ core_sub H a
  have hs : d ⊆ a.erase x := by
    intro y hy
    exact mem_erase.mpr ⟨fun h => hx (h ▸ hy),sub hy⟩
  refine mem_filter.mpr ⟨mem_powerset.mpr
    ((erase_subset _ _).trans (mem_powerset.mp hv)), Subset.antisymm ?_ ?_⟩
  · exact (core_mono H (erase_subset x a)).trans (show core H a ⊆ d by rw [hc])
  · have hd : core H d = d := by rw [← hc,core_fixed]
    exact (show d ⊆ core H d by rw [hd]).trans (core_mono H hs)

/-- A one-sided inequality suffices for non-product weights. -/
def EraseBound (v d : Finset α) (q : Finset α → ℝ) (p : ℝ) :=
  ∀ a ∈ fibre H v d, ∀ x ∈ a, x ∉ d → (1-p)*q a ≤ p*q (a.erase x)

noncomputable def bernWeight (v : Finset α) (p : ℝ) (a : Finset α) :=
  p^a.card * (1-p)^(v.card-a.card)

theorem bern_erase (v d : Finset α) (p : ℝ) :
    EraseBound H v d (bernWeight v p) p := by
  intro a ha x hx _
  have n := card_le_card (mem_powerset.mp (mem_filter.mp ha).1)
  have h := card_erase_add_one hx
  have m : v.card - (a.erase x).card = v.card - a.card + 1 := by omega
  unfold bernWeight
  rw [m,pow_succ,show p^a.card = p^(a.erase x).card * p by rw [← pow_succ,h]]
  exact le_of_eq (by ring)

theorem insert_bound (hq : ∀ a ∈ fibre H v d, 0 ≤ q a)
    (hp : 0 ≤ p) (hb : EraseBound H v d q p) (hx : x ∉ d) (ht : x ∉ t) :
    (∑ a ∈ (fibre H v d).filter (fun a => insert x t ⊆ a), q a) ≤
      p * ∑ a ∈ (fibre H v d).filter (fun a => t ⊆ a), q a := by
  let S := (fibre H v d).filter (fun a => t ⊆ a)
  let Y := S.filter (fun a => x ∈ a)
  let N := S.filter (fun a => x ∉ a)
  have eq : (fibre H v d).filter (fun a => insert x t ⊆ a) = Y := by
    ext a
    simp [Y,S,insert_subset_iff,and_comm,and_left_comm,and_assoc]
  have sub : Y.image (fun a => a.erase x) ⊆ N := by
    intro b h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    obtain ⟨ha,hts⟩ := mem_filter.mp (mem_filter.mp ha).1
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨fibre_erase H ha hx, fun y hy =>
      mem_erase.mpr ⟨fun h => ht (h ▸ hy),hts hy⟩⟩,not_mem_erase _ _⟩
  have inj : Set.InjOn (fun a : Finset α => a.erase x) ↑Y := by
    intro a ha b hbb h
    exact (insert_erase (mem_filter.mp ha).2).symm.trans
      ((congrArg (insert x) h).trans (insert_erase (mem_filter.mp hbb).2))
  have hle : (1-p) * (∑ a ∈ Y, q a) ≤ p * ∑ a ∈ N, q a := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg sub (f := q)
        (fun a ha _ => hq a (mem_filter.mp (mem_filter.mp ha).1).1)) hp)
    rw [sum_image inj,mul_sum,mul_sum]
    exact sum_le_sum fun a ha => hb a (mem_filter.mp (mem_filter.mp ha).1).1 x
      (mem_filter.mp ha).2 hx
  have split : (∑ a ∈ Y, q a) + (∑ a ∈ N, q a) = ∑ a ∈ S, q a :=
    sum_filter_add_sum_filter_not _ _ _
  rw [eq,← split]
  linarith

theorem forced_bound (hq : ∀ a ∈ fibre H v d, 0 ≤ q a)
    (hp : 0 ≤ p) (hb : EraseBound H v d q p) (ht : Disjoint t d) :
    (∑ a ∈ fibre H v d, if t ⊆ a then q a else 0) ≤
      p^t.card * ∑ a ∈ fibre H v d, q a := by
  rw [← sum_filter]
  induction t using Finset.induction_on with
  | empty => simp
  | @insert x t hx ih =>
    obtain ⟨hd,ht⟩ := disjoint_insert_left.mp ht
    rw [card_insert_of_not_mem hx,pow_succ',mul_assoc]
    exact (insert_bound H hq hp hb hd hx).trans (mul_le_mul_of_nonneg_left (ih ht) hp)

def incident (v d : Finset α) (x : α) :=
  (conflicts H v d v.card).filter fun f => x ∈ f

theorem outside_available (ha : a ∈ fibre H v d) (hy : x ∈ a) (hx : x ∉ d) :
    x ∈ available H v d := by
  obtain ⟨hv,hc⟩ := mem_filter.mp ha
  have sub : d ⊆ a := hc ▸ core_sub H a
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_powerset.mp hv hy,hx⟩,
    mem_sdiff.mpr ⟨mem_insert_self _ _,fun h => hx ?_⟩⟩
  rw [← hc]
  exact core_mono H (insert_subset hy sub) h

theorem missing_cause (ha : a ∈ fibre H v d) (hx : x ∈ available H v d)
    (hn : x ∉ available H v a) :
    x ∈ a ∨ ∃ f ∈ incident H v d x, f.erase x ⊆ a := by
  by_cases h : x ∈ a
  · exact Or.inl h
  right
  obtain ⟨hv,hd⟩ := mem_sdiff.mp (mem_filter.mp hx).1
  have hc : x ∈ core H (insert x a) := by
    apply Classical.byContradiction
    intro hh
    exact hn (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hv,h⟩,
      mem_sdiff.mpr ⟨mem_insert_self _ _,hh⟩⟩)
  obtain ⟨_,e,he,hs,hxe⟩ := mem_filter.mp hc
  have hm : x ∈ e \ d := mem_sdiff.mpr ⟨hxe,hd⟩
  have sub : e \ d ⊆ available H v d := by
    intro y hy
    obtain ⟨hye,hyd⟩ := mem_sdiff.mp hy
    rcases mem_insert.mp (hs hye) with rfl | hya
    · exact hx
    · exact outside_available H ha hya hyd
  have hv' : available H v d ⊆ v := (filter_subset _ _).trans sdiff_subset
  refine ⟨e \ d, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_image.mpr ⟨e,he,rfl⟩,
    ⟨x,hm⟩,sub,card_le_card (sub.trans hv')⟩,hm⟩,?_⟩
  intro y hy
  obtain ⟨ne,hy⟩ := mem_erase.mp hy
  exact (mem_insert.mp (hs (mem_sdiff.mp hy).1)).resolve_left ne

noncomputable def siteRisk (v d : Finset α) (x : α) (p : ℝ) :=
  p + ∑ f ∈ incident H v d x, p^(f.erase x).card

theorem site_loss (hq : ∀ a ∈ fibre H v d, 0 ≤ q a)
    (hp : 0 ≤ p) (hb : EraseBound H v d q p) (hx : x ∈ available H v d) :
    (∑ a ∈ fibre H v d, if x ∈ available H v d \ available H v a then q a else 0) ≤
      siteRisk H v d x p * ∑ a ∈ fibre H v d, q a := by
  have point : ∀ a ∈ fibre H v d,
      (if x ∈ available H v d \ available H v a then q a else 0) ≤
      (if ({x} : Finset α) ⊆ a then q a else 0) +
      ∑ f ∈ incident H v d x, if f.erase x ⊆ a then q a else 0 := by
    intro a ha
    have hn : ∀ f ∈ incident H v d x, 0 ≤ (if f.erase x ⊆ a then q a else 0) :=
      fun _ _ => by split_ifs; exact hq a ha; exact le_rfl
    have hs : 0 ≤ (if ({x} : Finset α) ⊆ a then q a else 0) := by
      split_ifs; exact hq a ha; exact le_rfl
    by_cases h : x ∈ available H v d \ available H v a
    case neg => rw [if_neg h]; exact add_nonneg hs (sum_nonneg hn)
    rw [if_pos h]
    obtain hxa | ⟨f,hf,hsub⟩ := missing_cause H ha hx (mem_sdiff.mp h).2
    · rw [if_pos (singleton_subset_iff.mpr hxa)]
      exact le_add_of_nonneg_right (sum_nonneg hn)
    · have hh := single_le_sum hn hf
      rw [if_pos hsub] at hh
      exact le_add_of_nonneg_of_le hs hh
  refine (sum_le_sum point).trans ?_
  unfold siteRisk
  rw [sum_add_distrib, sum_comm (s := fibre H v d) (t := incident H v d x), add_mul, sum_mul]
  apply add_le_add
  · have h := forced_bound H hq hp hb (t := {x})
      (disjoint_singleton_left.mpr (mem_sdiff.mp (mem_filter.mp hx).1).2)
    rw [card_singleton,pow_one] at h
    exact h
  · apply sum_le_sum
    intro f hf
    refine forced_bound H hq hp hb (disjoint_left.mpr ?_)
    intro y hy hyd
    have sub := (mem_filter.mp (mem_filter.mp hf).1).2.2.1
    exact (mem_sdiff.mp (mem_filter.mp (sub (mem_erase.mp hy).2)).1).2 hyd

theorem bern_site_loss (hp : 0 ≤ p) (hp' : p ≤ 1) (hx : x ∈ available H v d) :
    (∑ a ∈ fibre H v d, if x ∈ available H v d \ available H v a then bernWeight v p a else 0) ≤
      siteRisk H v d x p * ∑ a ∈ fibre H v d, bernWeight v p a := by
  have hh := sub_nonneg.mpr hp'
  exact site_loss H (by intros; unfold bernWeight; positivity) hp (bern_erase H v d p) hx

/-- A residual that loses no site remains an identical residual. -/
theorem incident_survives {f : Finset α} (ha : a ∈ fibre H v d)
    (hf : f ∈ incident H v d x) (hs : f ⊆ available H v a) :
    f ∈ incident H v a x := by
  obtain ⟨hf,hx⟩ := mem_filter.mp hf
  obtain ⟨hf,hn,_,hc⟩ := mem_filter.mp hf
  obtain ⟨e,he,eq⟩ := mem_image.mp hf
  have sub : d ⊆ a := by rw [← (mem_filter.mp ha).2]; exact core_sub H a
  have er : e \ a = f := by
    ext y
    constructor
    · intro h
      rw [← eq]
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,fun b => (mem_sdiff.mp h).2 (sub b)⟩
    · intro h
      have hy : y ∈ e \ d := by rwa [eq]
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,(mem_sdiff.mp (mem_filter.mp (hs h)).1).2⟩
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_image.mpr ⟨e,he,er⟩,hn,hs,hc⟩,hx⟩

theorem risk_charge (hp : 0 ≤ p) (ha : a ∈ fibre H v d) (x : α) :
    siteRisk H v d x p ≤ siteRisk H v a x p +
      ∑ f ∈ incident H v d x, p^(f.erase x).card *
        ∑ y ∈ f, if y ∈ available H v d \ available H v a then (1 : ℝ) else 0 := by
  let J := incident H v d x
  let K := incident H v a x
  let w := fun f : Finset α => p^(f.erase x).card
  have hsub : J.filter (fun f => f ⊆ available H v a) ⊆ K :=
    fun _ hf => incident_survives H ha (mem_filter.mp hf).1 (mem_filter.mp hf).2
  have keep := sum_le_sum_of_subset_of_nonneg hsub (f := w)
    (fun _ _ _ => pow_nonneg hp _)
  rw [sum_filter] at keep
  unfold siteRisk
  rw [add_assoc,add_le_add_iff_left]
  refine le_trans ?_ (add_le_add keep le_rfl)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro f hf
  have hn : ∀ y ∈ f, 0 ≤ (if y ∈ available H v d \ available H v a then (1 : ℝ) else 0) :=
    fun _ _ => by split_ifs <;> norm_num
  by_cases h : f ⊆ available H v a
  · rw [if_pos h]
    exact le_add_of_nonneg_right (mul_nonneg (pow_nonneg hp _) (sum_nonneg hn))
  rw [if_neg h,zero_add]
  obtain ⟨y,hy,hn'⟩ := not_subset.mp h
  have sub := (mem_filter.mp (mem_filter.mp hf).1).2.2.1
  have one := single_le_sum hn hy
  rw [if_pos (mem_sdiff.mpr ⟨sub hy,hn'⟩)] at one
  exact le_mul_of_one_le_right (pow_nonneg hp _) one

noncomputable def peak (v : Finset α) (hv : v.Nonempty) (p : ℝ) (d : Finset α) :=
  v.sup' hv fun x => siteRisk H v d x p

theorem site_peak (hv : v.Nonempty) (hx : x ∈ v) :
    siteRisk H v d x p ≤ peak H v hv p d :=
  le_sup' (fun y => siteRisk H v d y p) hx

theorem peak_nonneg (hv : v.Nonempty) (hp : 0 ≤ p) : 0 ≤ peak H v hv p d := by
  obtain ⟨x,hx⟩ := hv
  exact le_trans (add_nonneg hp (sum_nonneg fun _ _ => pow_nonneg hp _))
    (site_peak H ⟨x,hx⟩ hx)

theorem peak_site_loss (hv : v.Nonempty) (hq : ∀ a ∈ fibre H v d, 0 ≤ q a)
    (hp : 0 ≤ p) (hb : EraseBound H v d q p) (hx : x ∈ available H v d) :
    (∑ a ∈ fibre H v d, if x ∈ available H v d \ available H v a then q a else 0) ≤
      peak H v hv p d * ∑ a ∈ fibre H v d, q a :=
  (site_loss H hq hp hb hx).trans (mul_le_mul_of_nonneg_right
    (site_peak H hv (mem_sdiff.mp (mem_filter.mp hx).1).1) (sum_nonneg hq))

theorem peak_moment (hv : v.Nonempty) (hq : ∀ a ∈ fibre H v d, 0 ≤ q a)
    (hp : 0 ≤ p) (hb : EraseBound H v d q p)
    {r : ℕ} (rank : ∀ f ∈ conflicts H v d v.card, f.card ≤ r) :
    (∑ a ∈ fibre H v d, max (peak H v hv p d - peak H v hv p a) 0 * q a) ≤
      peak H v hv p d * r * peak H v hv p d * ∑ a ∈ fibre H v d, q a := by
  obtain ⟨x,hx,eq⟩ := exists_mem_eq_sup' hv (fun x => siteRisk H v d x p)
  have hpeak : peak H v hv p d = siteRisk H v d x p := eq
  have hn : 0 ≤ peak H v hv p d := peak_nonneg H hv hp
  refine le_trans (support_loss (fibre H v d) q _ (incident H v d x)
    (fun f => p^(f.erase x).card) id (fun a => available H v d \ available H v a)
    r (peak H v hv p d) hq (fun _ _ => pow_nonneg hp _) hn
    (fun f hf => rank f (mem_filter.mp hf).1) ?_ ?_) ?_
  · intro f hf y hy
    exact peak_site_loss H hv hq hp hb ((mem_filter.mp (mem_filter.mp hf).1).2.2.1 hy)
  · intro a ha
    apply max_le
    · have h := risk_charge H hp ha x
      have hu : siteRisk H v a x p ≤ peak H v hv p a := site_peak H hv hx
      dsimp only [id]
      linarith
    · apply sum_nonneg
      intro f _
      apply mul_nonneg (pow_nonneg hp _)
      apply sum_nonneg
      intro y _
      split_ifs <;> norm_num
  · apply mul_le_mul_of_nonneg_right _ (sum_nonneg hq)
    apply mul_le_mul_of_nonneg_right _ hn
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [hpeak]
    exact le_add_of_nonneg_left hp

noncomputable def activity (v : Finset α) (w : ℝ) (d : Finset α) :=
  w * (available H v d).card

theorem local_moments (hv : v.Nonempty) (hq : ∀ a ∈ fibre H v d, 0 ≤ q a)
    (hp : 0 ≤ p) (hb : EraseBound H v d q p) {w : ℝ} (hw : 0 ≤ w)
    {r : ℕ} (rank : ∀ f ∈ conflicts H v d v.card, f.card ≤ r)
    (small : 8 * r * peak H v hv p d ≤ 1) :
    (∑ a ∈ fibre H v d, |activity H v w d - activity H v w a| * q a) ≤
      activity H v w d * peak H v hv p d * ∑ a ∈ fibre H v d, q a ∧
    8 * (∑ a ∈ fibre H v d, max (peak H v hv p d - peak H v hv p a) 0 * q a) ≤
      peak H v hv p d * ∑ a ∈ fibre H v d, q a := by
  refine ⟨availability_moment H d hw (fun _ hx => peak_site_loss H hv hq hp hb hx), ?_⟩
  have hn : 0 ≤ peak H v hv p d := peak_nonneg H hv hp
  have h := mul_le_mul_of_nonneg_right small (mul_nonneg hn (sum_nonneg hq))
  linarith [peak_moment H hv hq hp hb rank]

theorem bern_comparison (hv : v.Nonempty) (hp : 0 ≤ p) (hp' : p ≤ 1)
    {w μ : ℝ} (hw : 0 ≤ w) (hμ : 0 ≤ μ) (hB : activity H v w d ≤ 2*μ)
    {r : ℕ} (rank : ∀ f ∈ conflicts H v d v.card, f.card ≤ r)
    (small : 8 * r * peak H v hv p d ≤ 1) :
    (∑ a ∈ fibre H v d, bernWeight v p a) ≤ 2 * ∑ a ∈ fibre H v d,
      if deviation (activity H v w) (peak H v hv p) μ d ≤
        18 * deviation (activity H v w) (peak H v hv p) μ a
      then bernWeight v p a else 0 := by
  have hn := sub_nonneg.mpr hp'
  have hq : ∀ a : Finset α, 0 ≤ bernWeight v p a := by
    intro a
    unfold bernWeight
    positivity
  obtain ⟨a,b⟩ := local_moments H hv (fun a _ => hq a) hp (bern_erase H v d p) hw rank small
  exact deviation_half H (fun a _ => hq a) _ _ μ d hμ hB (peak_nonneg H hv hp) a b

theorem erase_mono (hq : ∀ a ∈ fibre H v d, 0 ≤ q a)
    (hb : EraseBound H v d q p) {u : ℝ} (h : p ≤ u) :
    EraseBound H v d q u := by
  intro a ha x hx hd
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left h 1) (hq a ha)).trans
    ((hb a ha x hx hd).trans (mul_le_mul_of_nonneg_right h (hq _ (fibre_erase H ha hd))))

theorem bern_odds_moments (hv : v.Nonempty) (hp : 0 ≤ p) (hp' : p < 1)
    {r : ℕ} (rank : ∀ f ∈ conflicts H v d v.card, f.card ≤ r)
    (small : 8 * r * peak H v hv (p/(1-p)) d ≤ 1) :
    let w := p/(1-p)
    (∑ a ∈ fibre H v d, |activity H v w d - activity H v w a| * bernWeight v p a) ≤
      activity H v w d * peak H v hv w d * ∑ a ∈ fibre H v d, bernWeight v p a ∧
    8 * (∑ a ∈ fibre H v d, max (peak H v hv w d - peak H v hv w a) 0 * bernWeight v p a) ≤
      peak H v hv w d * ∑ a ∈ fibre H v d, bernWeight v p a := by
  have hn := sub_pos.mpr hp'
  have hw := div_nonneg hp hn.le
  have h : p ≤ p/(1-p) := (le_div_iff₀ hn).mpr (by nlinarith [sq_nonneg p])
  have hq : ∀ a ∈ fibre H v d, 0 ≤ bernWeight v p a := by
    intros
    unfold bernWeight
    positivity
  exact local_moments H hv hq hw (erase_mono H hq (bern_erase H v d p) h) hw rank small

end Conditioning
