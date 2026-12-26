import BinomialWindow

namespace Conditioning
open Finset
variable {α : Type*} [DecidableEq α] (H : Finset (Finset α))
variable {v d : Finset α} {i r U t : ℕ} {w μ A b : ℝ}

theorem hit_ratio (hi : i ≤ U) (hu : 0 < U) (ht : t ≤ i) :
    ((U-t).choose (i-t) : ℝ) ≤ ((i : ℝ)/U)^t * U.choose i := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h1 : t < U := by omega
    have h2 : t < i := by omega
    have h3 : 0 < (U : ℝ)-t := sub_pos.mpr (by exact_mod_cast h1)
    have h4 : 0 < (U : ℝ) := by exact_mod_cast hu
    have rec := Nat.succ_mul_choose_eq (U-(t+1)) (i-(t+1))
    rw [show (U-(t+1)).succ = U-t by omega,show (i-(t+1)).succ = i-t by omega] at rec
    have eq : ((U : ℝ)-t) * (U-(t+1)).choose (i-(t+1)) =
        ((U-t).choose (i-t) : ℝ) * ((i : ℝ)-t) := by
      rw [← Nat.cast_sub h1.le,← Nat.cast_sub h2.le]
      exact_mod_cast rec
    have step : ((U-(t+1)).choose (i-(t+1)) : ℝ) ≤
        ((i : ℝ)/U) * (U-t).choose (i-t) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ h4]
      apply le_of_mul_le_mul_left _ h3
      rw [← mul_assoc,eq]
      have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) t)
        (sub_nonneg.mpr (show (i : ℝ) ≤ U by exact_mod_cast hi))
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) ((U-t).choose (i-t))) h]
    rw [pow_succ',mul_assoc]
    exact step.trans (mul_le_mul_of_nonneg_left (ih h2.le) (by positivity))

theorem falling_lower (hi : i ≤ U) (hw : 0 ≤ w) (hm : 0 < μ)
    (hk : (i : ℝ) ≤ A*μ) (hb : |w*U-μ| ≤ b) :
    (1-A*(b+i*w)) * (μ^i / (i.factorial : ℝ)) ≤ (U.choose i : ℝ)*w^i := by
  let y := w * ((U+1-i : ℕ) : ℝ)
  have hy : 0 ≤ y := by unfold y; positivity
  have h : μ-y ≤ b+i*w := by
    unfold y
    rw [Nat.cast_sub (show i ≤ U+1 by omega),Nat.cast_add,Nat.cast_one]
    linarith [(abs_le.mp hb).1]
  have hb' := (abs_nonneg _).trans hb
  have e : 1-A*(b+i*w) ≤ (y/μ)^i := by
    have t := one_add_mul_le_pow (show -2 ≤ y/μ-1 by linarith [div_nonneg hy hm.le]) i
    rw [show 1+(y/μ-1) = y/μ by ring] at t
    have a := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) i)
    have f := mul_le_mul_of_nonneg_right hk (show 0 ≤ b+i*w by positivity)
    apply le_trans _ t
    apply le_of_mul_le_mul_right _ hm
    have g := div_mul_cancel₀ y hm.ne'
    linarith [congrArg (fun z : ℝ => (i : ℝ)*z) g]
  have f := mul_le_mul_of_nonneg_right e (pow_nonneg hm.le i)
  rw [div_pow,div_mul_cancel₀ _ (pow_ne_zero _ hm.ne')] at f
  have le : (((U+1-i : ℕ) : ℝ))^i ≤ (i.factorial : ℝ)*U.choose i := by
    exact_mod_cast (show (U+1-i)^i ≤ i.factorial * U.choose i by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.pow_sub_le_descFactorial U i)
  rw [← mul_div_assoc,div_le_iff₀ (by exact_mod_cast Nat.factorial_pos i)]
  unfold y at f
  rw [mul_pow] at f
  linarith [mul_le_mul_of_nonneg_left le (pow_nonneg hw i)]

theorem conflict_weight (hv : v.Nonempty) (hw : 0 ≤ w) (i : ℕ) :
    2 * (∑ f ∈ conflicts H v d i, w^f.card) ≤
      activity H v w d * peak H v hv w d := by
  let V := available H v d
  let C := conflicts H v d i
  have sub : V ⊆ v := (filter_subset _ _).trans sdiff_subset
  have h1 : ∀ f ∈ C, 2*w^f.card ≤ ∑ x ∈ V, if x ∈ f then w^f.card else 0 := by
    intro f hf
    have sf : f ⊆ V := (mem_filter.mp hf).2.2.1
    have eq : V.filter (fun x => x ∈ f) = f := by
      ext x
      rw [mem_filter]
      exact ⟨And.right, fun h => ⟨sf h,h⟩⟩
    rw [← sum_filter,eq,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast conflict_size H hf) (by positivity)
  have h2 : ∀ x ∈ V, (∑ f ∈ C, if x ∈ f then w^f.card else 0) ≤
      w * peak H v hv w d := by
    intro x hx
    have inc : C.filter (fun f => x ∈ f) ⊆ incident H v d x := by
      intro f hf
      obtain ⟨hf,hy⟩ := mem_filter.mp hf
      obtain ⟨he,hn,hs,_⟩ := mem_filter.mp hf
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨he,hn,hs,card_le_card (hs.trans sub)⟩,hy⟩
    rw [← sum_filter]
    refine le_trans (sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ => pow_nonneg hw _)) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (site_peak H hv (sub hx)) hw)
    unfold siteRisk
    rw [mul_add,mul_sum]
    refine le_add_of_nonneg_of_le (mul_nonneg hw hw) (le_of_eq ?_)
    apply sum_congr rfl
    intro f hf
    rw [← pow_succ',card_erase_add_one (mem_filter.mp hf).2]
  rw [mul_sum]
  refine (sum_le_sum h1).trans ?_
  rw [sum_comm]
  refine (sum_le_sum h2).trans (le_of_eq ?_)
  rw [sum_const,nsmul_eq_mul,activity]
  unfold V
  ring

theorem relative_loss (hv : v.Nonempty) (hw : 0 ≤ w)
    (hu : 0 < (available H v d).card) (hi : i ≤ (available H v d).card)
    (ha : 1 ≤ A) (hscale : (i : ℝ)/(available H v d).card ≤ A*w)
    (rank : ∀ f ∈ conflicts H v d i, f.card ≤ r) :
    (lossCap H v d i : ℝ) ≤ (A^r * (activity H v w d * peak H v hv w d / 2)) *
      (available H v d).card.choose i := by
  let n := (available H v d).card
  have ha' : 0 ≤ A := by linarith
  have hcap : lossCap H v d i ≤ ∑ f ∈ conflicts H v d i, (n-f.card).choose (i-f.card) :=
    min_le_right _ _
  refine le_trans (Nat.cast_le.mpr hcap) ?_
  rw [Nat.cast_sum]
  have bound : (∑ f ∈ conflicts H v d i, w^f.card) ≤
      activity H v w d * peak H v hv w d / 2 := by linarith [conflict_weight H (d := d) hv hw i]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left bound (pow_nonneg ha' r)) (by positivity))
  rw [mul_sum,sum_mul]
  apply sum_le_sum
  intro f hf
  have ht := (mem_filter.mp hf).2.2.2
  refine (hit_ratio hi hu ht).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  refine (pow_le_pow_left₀ (by positivity) hscale f.card).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha (rank f hf)) (by positivity)

theorem good_count (hv : v.Nonempty) (hw : 0 ≤ w) (hm : 0 < μ)
    (ha : 1 ≤ A) (hk : (i : ℝ) ≤ A*μ)
    (hdev : deviation (activity H v w) (peak H v hv w) μ d ≤ b)
    (hb : b ≤ μ/2) (hs : A*b ≤ μ/2)
    (rank : ∀ f ∈ conflicts H v d i, f.card ≤ r) :
    let M := ((available H v d).card.choose i : ℝ) * w^i
    let P := μ^i / (i.factorial : ℝ)
    M ≤ Real.exp (A*b)*P ∧
    (1-A*(1+A)*b)*P ≤ M ∧
    (lossCap H v d i : ℝ) ≤ ((2*A)^r*b) * (available H v d).card.choose i := by
  let n := (available H v d).card
  let δ := peak H v hv w d
  have hδ : 0 ≤ δ := peak_nonneg H hv hw
  have hbase : w ≤ δ := by
    obtain ⟨x,hx⟩ := hv
    exact le_trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => pow_nonneg hw _))
      (site_peak H ⟨x,hx⟩ hx)
  change |w*n-μ| + μ*δ ≤ b at hdev
  have hd : |w*n-μ| ≤ b := by linarith [mul_nonneg hm.le hδ]
  have hμ : μ*δ ≤ b := by linarith [abs_nonneg (w*n-μ)]
  obtain ⟨l,u⟩ := abs_le.mp hd
  have hA : 0 ≤ A := by linarith
  have npos : 0 < n := by
    by_contra! h
    have eq : n = 0 := by omega
    rw [eq,Nat.cast_zero] at l
    linarith
  have hlow : μ/2 ≤ w*n := by linarith
  have ih : i ≤ n := by
    have h' : (i : ℝ) ≤ n := by
      apply le_of_mul_le_mul_right _ hm
      have h1 : A*μ*w ≤ μ/2 := by
        linarith [mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left hbase hm.le).trans hμ) hA]
      linarith [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) n),
        mul_le_mul_of_nonneg_right hk hm.le,
        mul_le_mul_of_nonneg_left hlow (show 0 ≤ A*μ by positivity)]
    exact_mod_cast h'
  have scale : (i : ℝ)/n ≤ 2*A*w := by
    apply (div_le_iff₀ (by positivity : 0 < (n : ℝ))).mpr
    linarith [mul_le_mul_of_nonneg_left hlow hA]
  refine ⟨(unrestricted_ratio n i hw hm hk).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hd hA)) (by positivity)),?_,?_⟩
  · refine le_trans ?_ (falling_lower ih hw hm hk hd)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have h' : (i : ℝ)*w ≤ A*b := by
      linarith [mul_le_mul_of_nonneg_right hk hw,mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hbase hm.le).trans hμ) hA]
    linarith [mul_le_mul_of_nonneg_left h' hA]
  · refine (relative_loss H hv hw npos ih (by linarith : 1 ≤ 2*A) scale rank).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
    change w*n*δ/2 ≤ b
    linarith [mul_le_mul_of_nonneg_right (show w*n ≤ 2*μ by linarith) hδ]

theorem combine_errors {F J T x y u l g ρ e : ℝ}
    (hf : 0 ≤ F) (ht : 0 ≤ T) (hy : 0 < y)
    (hu : 0 ≤ u) (hl : 0 ≤ l) (hl' : l ≤ 1) (hg : 0 ≤ g) (hr : 0 ≤ ρ)
    (ratio : |x/y-1| ≤ ρ) (up : F*y ≤ u*T*x) (low : (1-g)*T*x ≤ F*y)
    (loss : J ≤ l*F) (plus : u*(1+ρ) ≤ 1+e) (minus : g+l+ρ ≤ e) :
    F ≤ (1+e)*T ∧ (1-e)*T + J ≤ F := by
  obtain ⟨a,b⟩ := abs_le.mp ratio
  have h1 := (le_div_iff₀ hy).mp (show 1-ρ ≤ x/y by linarith)
  have h2 := (div_le_iff₀ hy).mp (show x/y ≤ 1+ρ by linarith)
  constructor
  · apply le_of_mul_le_mul_right _ hy
    linarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg hu ht),
      mul_le_mul_of_nonneg_right plus (mul_nonneg ht hy.le)]
  · by_cases h : 1 ≤ g
    · linarith [mul_le_mul_of_nonneg_right hl' hf,
        mul_nonpos_of_nonpos_of_nonneg (show 1-e ≤ 0 by linarith) ht]
    have f : (1-g-ρ)*T ≤ F := by
      apply le_of_mul_le_mul_right _ hy
      have h' := mul_le_mul_of_nonneg_left h1
        (mul_nonneg (show 0 ≤ 1-g by linarith) ht)
      linarith [show 0 ≤ g*ρ*T*y by positivity]
    linarith [mul_le_mul_of_nonneg_left f (sub_nonneg.mpr hl'),
      mul_le_mul_of_nonneg_right minus ht,
      show 0 ≤ l*g*T by positivity,show 0 ≤ l*ρ*T by positivity]

theorem good_fixed {p e : ℝ} {s R m : ℕ}
    (c : Center v p m) (hp : p ≤ 1/2) (hv : v.Nonempty) (hd : d.card = s)
    (hi : s+i ≤ v.card) (lo : m ≤ s+R) (up : s+i ≤ m+R)
    (small : 2*(R : ℝ)*(R+1) ≤ m)
    (hw : w = p/(1-p)) (hm : 0 < μ) (ha : 1 ≤ A) (hk : (i : ℝ) ≤ A*μ)
    (hdev : deviation (activity H v w) (peak H v hv w) μ d ≤ b)
    (hb : b ≤ μ/2) (hs : A*b ≤ μ/2)
    (rank : ∀ f ∈ conflicts H v d i, f.card ≤ r)
    (hl : (2*A)^r*b ≤ 1)
    (plus : Real.exp (A*b)*(1+2*((R : ℝ)*(R+1)/m)) ≤ 1+e)
    (minus : A*(1+A)*b+(2*A)^r*b+2*((R : ℝ)*(R+1)/m) ≤ e) :
    freeMass H v s i d ≤ (1+e)*target v s (Real.exp (-μ)) (poissonMass μ i) d ∧
    (1-e)*target v s (Real.exp (-μ)) (poissonMass μ i) d + lossMass H v s i d ≤
      freeMass H v s i d := by
  have hn := sub_pos.mpr c.lt
  have hpos := c.pos
  have hw' : 0 ≤ w := hw.symm ▸ div_nonneg hpos.le hn.le
  have hA : 0 ≤ A := by linarith
  have hb' : 0 ≤ b := by
    refine le_trans ?_ hdev
    exact add_nonneg (abs_nonneg _) (mul_nonneg hm.le (peak_nonneg H hv hw'))
  have hq : 0 ≤ bernWeight v p d := by unfold bernWeight; positivity
  obtain ⟨u,l,f⟩ := good_count H hv hw' hm ha hk hdev hb hs rank
  have hcenter : 0 < (m : ℝ) := by exact_mod_cast c.inside
  have hy : 0 < sizeMass v p (s+i) :=
    lt_of_lt_of_le (by positivity) (c.mass_bounds hp (by omega) up small).1
  have ratio := c.ratio_explicit (k := s) (j := s+i) hp lo (by omega) (by omega) up small
  refine combine_errors (by unfold freeMass; positivity)
    (by unfold target poissonMass; positivity) hy (by positivity) (by positivity) hl
    (by positivity) (by positivity) ratio ?_ ?_ ?_ plus minus
  · rw [mul_assoc,target_change hd (by omega),← mul_assoc,free_change H hd hi c.lt,← hw]
    exact mul_le_mul_of_nonneg_right u hq
  · rw [mul_assoc,target_change hd (by omega),← mul_assoc,free_change H hd hi c.lt,← hw]
    exact mul_le_mul_of_nonneg_right l hq
  · unfold lossMass freeMass
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right f (by positivity)

theorem rank_residual (rank : ∀ f ∈ H, f.card ≤ r)
    {f : Finset α} (hf : f ∈ conflicts H v d i) : f.card ≤ r := by
  obtain ⟨g,hg,rfl⟩ := mem_image.mp (mem_filter.mp hf).1
  exact (card_le_card sdiff_subset).trans (rank g hg)

noncomputable def ordinaryTail (v : Finset α) (hv : v.Nonempty) (p μ : ℝ) :=
  tailMass v (bernWeight v p)
    (deviation (activity H v (p/(1-p))) (peak H v hv (p/(1-p))) μ)

noncomputable def midFactor (m i : ℕ) (A μ h : ℝ) :=
  32 * Real.sqrt m * Real.exp ((A+4)*(18*h)) * poissonMass μ i

noncomputable def farFactor (N m i : ℕ) (p μ : ℝ) :=
  ((N.choose i : ℝ)*(p/(1-p))^i + μ^i/(i.factorial : ℝ)) * (16 * Real.sqrt m)

/-- Finite fixed-size extension budget with ordinary tails as the only
distributional inputs. The cutoff b is the far threshold. -/
theorem ordinary_budget {p e M ρ : ℝ} {s R m N : ℕ}
    (c : Center v p m) (hp : p ≤ 1/2) (hv : v.Nonempty)
    (hi : s+i ≤ v.card) (lo : m ≤ s+R) (up : s+i ≤ m+R)
    (small : 2*(R : ℝ)*(R+1) ≤ m)
    (hm : 0 < μ) (ha : 1 ≤ A) (hk : (i : ℝ) ≤ A*μ) (he : 0 ≤ e)
    (rank : ∀ f ∈ H, f.card ≤ r)
    (t : ℕ → ℝ) (ht : 18*t 0 ≤ μ/2) (hs : A*(18*t 0) ≤ μ/2)
    (hl : (2*A)^r*(18*t 0) ≤ 1)
    (plus : Real.exp (A*(18*t 0))*(1+2*((R : ℝ)*(R+1)/m)) ≤ 1+e)
    (minus : A*(1+A)*(18*t 0)+(2*A)^r*(18*t 0)+2*((R : ℝ)*(R+1)/m) ≤ e)
    (hb : b ≤ μ) (hr : 8*r*b ≤ μ) (hend : b ≤ 18*t N)
    (hM : 0 ≤ M) (hρ : 0 ≤ ρ) (hρ' : ρ < 1)
    (decay : ∀ n ∈ range N, midFactor m i A μ (t (n+1)) *
      ordinaryTail H v hv p μ (t n) ≤ M*ρ^n)
    (cost : farFactor v.card m i p μ * ordinaryTail H v hv p μ b +
      2*M/(1-ρ) ≤ e*poissonMass μ i) :
    Budget H v s i (Real.exp (-μ)) (poissonMass μ i) e := by
  let w := p/(1-p)
  let B := activity H v w
  let D := peak H v hv w
  have hp0 := c.pos
  have hp1 := sub_pos.mpr c.lt
  have hw : 0 ≤ w := div_nonneg hp0.le hp1.le
  have hq : ∀ a ∈ v.powerset, 0 ≤ bernWeight v p a := by
    intros
    unfold bernWeight
    positivity
  have hA : 0 ≤ A := by linarith
  have aux : ∀ x, deviation B D μ x ≤ b → B x ≤ 2*μ ∧ 8*r*D x ≤ 1 := by
    intro x h
    unfold deviation at h
    have hd : 0 ≤ D x := peak_nonneg H hv hw
    constructor
    · linarith [le_abs_self (B x-μ),mul_nonneg hm.le hd]
    · apply le_of_mul_le_mul_left _ hm
      have h1 : μ*D x ≤ b := by linarith [abs_nonneg (B x-μ)]
      linarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) r)]
  refine budget_from_tails H hq B D t (fun n => midFactor m i A μ (t (n+1)))
    (by positivity) (by unfold poissonMass; positivity) he hm.le
    (by unfold farFactor; positivity : 0 ≤ farFactor v.card m i p μ)
    (by intros; unfold midFactor poissonMass; positivity) hend hM (by norm_num : (0 : ℝ) ≤ 1)
    hρ hρ' ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simpa only [mul_one] using decay
  · simpa only [mul_one] using cost
  · intro x hx h
    exact (good_fixed H c hp hv (mem_powersetCard.mp (mem_filter.mp hx).1).2 hi lo up
      small rfl hm ha hk h ht hs (fun _ hf => rank_residual H rank hf) hl plus minus).1
  · intro x hx h
    exact (good_fixed H c hp hv (mem_powersetCard.mp (mem_filter.mp hx).1).2 hi lo up
      small rfl hm ha hk h ht hs (fun _ hf => rank_residual H rank hf) hl plus minus).2
  · intro x hx _ _
    exact c.far_window H (mem_powersetCard.mp (mem_filter.mp hx).1).2 hi hp hm.le lo up small
  · intro x _ _ h
    exact ⟨(aux x h).1,peak_nonneg H hv hw,bern_odds_moments H hv hp0.le c.lt
      (fun _ hf => rank_residual H rank hf) (aux x h).2⟩
  · intro n _ x hx h _ htop
    exact c.mid_window H hv hx hi hp rfl hm hA hk (aux x h).1 htop lo up small

/-! Collect the hypotheses once for a center j. The tail estimates
are independent of the varying initial size s. -/
structure WindowInputs (v : Finset α) (hv : v.Nonempty) (m R j T r : ℕ)
    (p μ A e : ℝ) where
  center : Center v p m
  sparse : p ≤ 1/2
  rank : ∀ f ∈ H, f.card ≤ r
  start : 1 ≤ T
  room : T ≤ j
  fits : j+T ≤ v.card
  left : m ≤ j-T+R
  right : j+T ≤ m+R
  small : 2*(R : ℝ)*(R+1) ≤ m
  mean : 0 < μ
  scale : 1 ≤ A
  levels : (T : ℝ) ≤ A*μ
  error : 0 ≤ e
  tiny : e ≤ 1/16
  N : ℕ
  t : ℕ → ℝ
  cutoff : ℝ
  first : 18*t 0 ≤ μ/2
  scaled : A*(18*t 0) ≤ μ/2
  loss : (2*A)^r*(18*t 0) ≤ 1
  plus : Real.exp (A*(18*t 0))*(1+2*((R : ℝ)*(R+1)/m)) ≤ 1+e
  minus : A*(1+A)*(18*t 0)+(2*A)^r*(18*t 0)+2*((R : ℝ)*(R+1)/m) ≤ e
  far : cutoff ≤ μ
  localSmall : 8*r*cutoff ≤ μ
  endpt : cutoff ≤ 18*t N
  M : ℕ → ℝ
  ρ : ℝ
  pos : ∀ k ≤ T, 0 ≤ M k
  ratio : 0 ≤ ρ
  decayRate : ρ < 1
  decay : ∀ k ≤ T, ∀ n ∈ range N, midFactor m k A μ (t (n+1)) *
    ordinaryTail H v hv p μ (t n) ≤ M k * ρ^n
  cost : ∀ k ≤ T, farFactor v.card m k p μ * ordinaryTail H v hv p μ cutoff +
    2*M k/(1-ρ) ≤ e*poissonMass μ k
  shift : (T : ℝ)/((j-T : ℕ)+1 : ℝ) * (2*poissonMass μ 1/Real.exp (-μ)) ≤ e

/-- The direct interface allows sharper truncation estimates when available. -/
structure OrdinaryWindow (v : Finset α) (hv : v.Nonempty) (m R j T r : ℕ)
    (p μ A e : ℝ) extends WindowInputs H v hv m R j T r p μ A e where
  poissonLo : 1-e ≤ ∑ k ∈ range (T+1), poissonMass μ k
  poissonHi : (∑ k ∈ range (T+1), poissonMass μ k) ≤ 1
  observed : 1-e ≤ ∑ k ∈ range (T+1), levelProb H v j k

namespace OrdinaryWindow
variable {H} {hv : v.Nonempty} {m R j T : ℕ} {p e : ℝ}
variable (c : OrdinaryWindow H v hv m R j T r p μ A e)
include c

theorem budget {s k : ℕ} (lo : j-T ≤ s) (hi : s+k ≤ j+T) (hk : k ≤ T) :
    Budget H v s k (Real.exp (-μ)) (poissonMass μ k) e := by
  exact ordinary_budget H c.center c.sparse hv (hi.trans c.fits)
    (c.left.trans (Nat.add_le_add_right lo R)) (hi.trans c.right) c.small
    c.mean c.scale ((show (k : ℝ) ≤ T by exact_mod_cast hk).trans c.levels) c.error
    c.rank c.t c.first c.scaled c.loss c.plus c.minus c.far c.localSmall c.endpt
    (c.pos k hk) c.ratio c.decayRate (c.decay k hk) (c.cost k hk)

theorem base : |voidMass H v j / Real.exp (-μ) - 1| ≤ 8*e := by
  have hm := c.mean
  refine void_from_extensions H c.start c.room c.fits (Real.exp_pos _) c.error
    (by linarith [c.tiny]) (poissonMass μ) (by intros; unfold poissonMass; positivity)
    c.poissonLo c.poissonHi c.observed c.shift ?_
  intro s lo _ k hk h
  have := c.start
  exact c.budget lo (by omega) hk

theorem conditional (hk : i ≤ T) :
    0 < levelProb H v (j+i) i ∧
    |levelProb H v (j+i) i / poissonMass μ i - 1| ≤ 11*e ∧
    (∑ d ∈ voidSets H v j, |atom H v j i d / levelProb H v (j+i) i -
      1 / ((voidSets H v j).card : ℝ)|) ≤ 6*e := by
  have hm := c.mean
  exact conditional_from_extensions H (c.budget (Nat.sub_le j T) (Nat.add_le_add_left hk j) hk)
    c.error c.tiny (by unfold poissonMass; positivity) c.base

end OrdinaryWindow

end Conditioning
