import SlopeLimit

/-! Exact parametrization of strictly positive slopes by coprime offsets. -/
namespace Conditioning.Square
open Finset Real Filter Topology RandomGrid
noncomputable section

variable {n a b A B : ℕ}

def codes (a b A B n : ℕ) :=
  (Icc 1 a).sigma fun u => (Ico 0 (n+1)).sigma fun h =>
    if u.Coprime h then (Icc 1 (min (a/u) (b/h))) ×ˢ (Icc 1 (min (A/u) (B/h))) else ∅

theorem codes_card (a b A B n : ℕ) :
    ((codes a b A B n).card:ℝ) = slopes a b A B n := by
  rw [codes,card_sigma,Nat.cast_sum]
  apply sum_congr rfl
  intro u _
  rw [card_sigma,Nat.cast_sum]
  apply sum_congr rfl
  intro h _
  unfold slopeTerm
  split <;> simp [card_product,Nat.card_Icc]

theorem mem_codes {u h k l : ℕ} (hb : b ≤ n) :
    ⟨u,h,k,l⟩ ∈ codes a b A B n ↔
      0 < u ∧ 0 < h ∧ u.Coprime h ∧ 0 < k ∧ 0 < l ∧
      k*u ≤ a ∧ k*h ≤ b ∧ l*u ≤ A ∧ l*h ≤ B := by
  simp only [codes,mem_sigma,mem_Icc,mem_Ico]
  by_cases hc : u.Coprime h
  · rw [if_pos hc,mem_product,mem_Icc,mem_Icc]
    by_cases hh : 0 < h
    · by_cases hu : 0 < u
      · simp only [le_min_iff,Nat.le_div_iff_mul_le hu,Nat.le_div_iff_mul_le hh]
        constructor
        · rintro ⟨_,_,⟨hk,h₁,h₂⟩,hl,h₃,h₄⟩
          exact ⟨hu,hh,hc,hk,hl,h₁,h₂,h₃,h₄⟩
        · rintro ⟨_,_,_,hk,hl,h₁,h₂,h₃,h₄⟩
          exact ⟨⟨hu,(Nat.le_mul_of_pos_left _ hk).trans h₁⟩,
            ⟨Nat.zero_le _,Nat.lt_succ_of_le ((Nat.le_mul_of_pos_left _ hk).trans (h₂.trans hb))⟩,
            ⟨hk,h₁,h₂⟩,hl,h₃,h₄⟩
      · simp [show u = 0 by omega]
    · simp [show h = 0 by omega]; omega
  · simp [hc]

def rectangles (a b A B : ℕ) :=
  ((Icc 1 a ×ˢ Icc 1 b) ×ˢ (Icc 1 A ×ˢ Icc 1 B)).filter fun p =>
    p.1.1*p.2.2 = p.1.2*p.2.1

theorem mem_rect {i j r s : ℕ} :
    ((i,j),(r,s)) ∈ rectangles a b A B ↔
      ((0 < i ∧ i ≤ a) ∧ (0 < j ∧ j ≤ b)) ∧
      ((0 < r ∧ r ≤ A) ∧ (0 < s ∧ s ≤ B)) ∧ i*s = j*r := by
  simp only [rectangles,mem_filter,mem_product,mem_Icc,and_assoc]
  rfl

theorem code_bijection (a A B : ℕ) (hb : b ≤ n) :
    (codes a b A B n).card = (rectangles a b A B).card := by
  apply card_bij (fun p _ => ((p.2.2.1*p.1,p.2.2.1*p.2.1),(p.2.2.2*p.1,p.2.2.2*p.2.1)))
  · rintro ⟨u,h,k,l⟩ hp
    obtain ⟨hu,hh,_,hk,hl,h₁,h₂,h₃,h₄⟩ := (mem_codes hb).mp hp
    exact mem_rect.mpr ⟨⟨⟨Nat.mul_pos hk hu,h₁⟩,Nat.mul_pos hk hh,h₂⟩,
      ⟨⟨Nat.mul_pos hl hu,h₃⟩,Nat.mul_pos hl hh,h₄⟩,by ring⟩
  · rintro ⟨u,h,k,l⟩ hp ⟨v,g,r,s⟩ hq he
    obtain ⟨hu,_,hc,hk,_⟩ := (mem_codes hb).mp hp
    obtain ⟨_,_,hc',_,_⟩ := (mem_codes hb).mp hq
    have hg := congrArg (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.1.gcd p.1.2) he
    simp only [Nat.gcd_mul_left,hc.gcd_eq_one,hc'.gcd_eq_one,mul_one] at hg
    subst r
    simp only [Prod.mk.injEq,Nat.mul_right_inj hk.ne'] at he
    obtain ⟨⟨rfl,rfl⟩,he,_⟩ := he
    have := (Nat.mul_left_inj hu.ne').mp he
    subst s
    rfl
  · rintro ⟨⟨i,j⟩,r,s⟩ hp
    obtain ⟨⟨⟨hi,hia⟩,hj,hjb⟩,⟨⟨hr,hrA⟩,hs,hsB⟩,he⟩ := mem_rect.mp hp
    let k := i.gcd j
    let u := i/k
    let h := j/k
    have hk : 0 < k := Nat.gcd_pos_of_pos_left _ hi
    have hu : k*u = i := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have hh : k*h = j := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    have hu' : 0 < u := Nat.div_pos (Nat.gcd_le_left _ hi) hk
    have hh' : 0 < h := Nat.div_pos (Nat.gcd_le_right _ hj) hk
    have hc : u.Coprime h := Nat.coprime_div_gcd_div_gcd hk
    have hem : u*s = h*r := by
      apply Nat.eq_of_mul_eq_mul_left hk
      rwa [← mul_assoc,← mul_assoc,hu,hh]
    have hd : u ∣ r := hc.dvd_of_dvd_mul_left (by rw [← hem]; exact dvd_mul_right _ _)
    let l := r/u
    have hl : l*u = r := Nat.div_mul_cancel hd
    have hl' : 0 < l := Nat.div_pos (Nat.le_of_dvd hr hd) hu'
    have hlh : l*h = s := by
      apply Nat.eq_of_mul_eq_mul_left hu'
      rw [hem,← hl]
      ring
    refine ⟨⟨u,h,k,l⟩,(mem_codes hb).mpr ⟨hu',hh',hc,hk,hl',hu.trans_le hia,hh.trans_le hjb,
      hl.trans_le hrA,hlh.trans_le hsB⟩,?_⟩
    simp only [hu,hh,hl,hlh]

variable {x y z : Point n}

def rising (x : Point n) := (univ : Finset (Point n × Point n)).filter fun p =>
  p.1.1 < x.1 ∧ x.1 < p.2.1 ∧ p.1.2 < x.2 ∧ x.2 < p.2.2 ∧ det x p.1 p.2 = 0

theorem mem_rising :
    (y,z) ∈ rising x ↔
      y.1 < x.1 ∧ x.1 < z.1 ∧ y.2 < x.2 ∧ x.2 < z.2 ∧ det x y z = 0 := by
  simp [rising]

theorem offsets_det (hi : y.1 < x.1) (hj : y.2 < x.2) (hr : x.1 < z.1) (hs : x.2 < z.2) :
    det x y z = 0 ↔ (x.1.val-y.1.val)*(z.2.val-x.2.val) =
      (x.2.val-y.2.val)*(z.1.val-x.1.val) := by
  rw [← Int.natCast_inj]
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : y.1.val ≤ x.1.val),
    Nat.cast_sub (by omega : x.2.val ≤ z.2.val),Nat.cast_sub (by omega : y.2.val ≤ x.2.val),
    Nat.cast_sub (by omega : x.1.val ≤ z.1.val)]
  unfold det
  constructor <;> intro h <;> linarith

theorem rising_card (x : Point n) :
    ((rising x).card:ℝ) = slopes x.1.val x.2.val (otherSide x.1) (otherSide x.2) n := by
  rw [← codes_card,code_bijection _ _ _ x.2.isLt.le]
  congr 1
  apply card_bij (fun p _ => ((x.1.val-p.1.1.val,x.2.val-p.1.2.val),
    (p.2.1.val-x.1.val,p.2.2.val-x.2.val)))
  · rintro ⟨y,z⟩ h
    obtain ⟨hi,hr,hj,hs,he⟩ := mem_rising.mp h
    dsimp only
    exact mem_rect.mpr ⟨⟨by omega,by omega⟩,⟨by unfold otherSide; omega,
      by unfold otherSide; omega⟩,(offsets_det hi hj hr hs).mp he⟩
  · rintro ⟨y,z⟩ h ⟨v,w⟩ g he
    obtain ⟨hy,hz,hy',hz',_⟩ := mem_rising.mp h
    obtain ⟨hv,hw,hv',hw',_⟩ := mem_rising.mp g
    simp only [Prod.mk.injEq] at he
    simp only [Prod.mk.injEq]
    constructor <;> apply Prod.ext <;> omega
  · rintro ⟨⟨i,j⟩,r,s⟩ hp
    obtain ⟨⟨⟨hi,hia⟩,hj,hjb⟩,⟨⟨hr,hrA⟩,hs,hsB⟩,he⟩ := mem_rect.mp hp
    unfold otherSide at hrA hsB
    let y : Point n := (⟨x.1.val-i,by omega⟩,⟨x.2.val-j,by omega⟩)
    let z : Point n := (⟨x.1.val+r,by omega⟩,⟨x.2.val+s,by omega⟩)
    have hi' : y.1 < x.1 := by change x.1.val-i < x.1.val; omega
    have hj' : y.2 < x.2 := by change x.2.val-j < x.2.val; omega
    have hr' : x.1 < z.1 := by change x.1.val < x.1.val+r; omega
    have hs' : x.2 < z.2 := by change x.2.val < x.2.val+s; omega
    have e₁ : x.1.val-y.1.val = i := by dsimp [y]; omega
    have e₂ : x.2.val-y.2.val = j := by dsimp [y]; omega
    have e₃ : z.1.val-x.1.val = r := by dsimp [z]; omega
    have e₄ : z.2.val-x.2.val = s := by dsimp [z]; omega
    refine ⟨(y,z),mem_rising.mpr ⟨hi',hr',hj',hs', (offsets_det hi' hj' hr' hs').mpr ?_⟩,?_⟩
    · rwa [e₁,e₂,e₃,e₄]
    · simp only [e₁,e₂,e₃,e₄]

def falling (x : Point n) := (univ : Finset (Point n × Point n)).filter fun p =>
  p.1.1 < x.1 ∧ x.1 < p.2.1 ∧ x.2 < p.1.2 ∧ p.2.2 < x.2 ∧ det x p.1 p.2 = 0

theorem mem_falling :
    (y,z) ∈ falling x ↔
      y.1 < x.1 ∧ x.1 < z.1 ∧ x.2 < y.2 ∧ z.2 < x.2 ∧ det x y z = 0 := by
  simp [falling]

def reflectY (x : Point n) : Point n := (x.1,x.2.rev)

theorem reflect_det (x y z : Point n) :
    det (reflectY x) (reflectY y) (reflectY z) = -det x y z := by
  have h (i : Fin n) : (i.rev.val:ℤ) = n - ((i.val:ℤ)+1) := by
    rw [Fin.val_rev]
    omega
  simp only [det,reflectY,h]
  ring

theorem falling_card (x : Point n) :
    ((falling x).card:ℝ) = slopes x.1.val (otherSide x.2) (otherSide x.1) x.2.val n := by
  have he : (falling x).card = (rising (reflectY x)).card := by
    let f := fun p : Point n × Point n => (reflectY p.1,reflectY p.2)
    apply card_bij' (fun p _ => f p) (fun p _ => f p)
    · rintro ⟨y,z⟩ h
      obtain ⟨h₁,h₂,h₃,h₄,hd⟩ := mem_falling.mp h
      refine mem_rising.mpr ⟨h₁,h₂,?_,?_,by rw [reflect_det,hd,neg_zero]⟩
      · change y.2.rev < x.2.rev
        simpa using h₃
      · change x.2.rev < z.2.rev
        simpa using h₄
    · rintro ⟨y,z⟩ h
      obtain ⟨h₁,h₂,h₃,h₄,hd⟩ := mem_rising.mp h
      have hz := reflect_det (reflectY x) y z
      rw [hd,neg_zero] at hz
      refine mem_falling.mpr ⟨h₁,h₂,?_,?_,by simpa [reflectY] using hz⟩
      · simpa [reflectY] using (Fin.rev_lt_rev.mpr h₃)
      · simpa [reflectY] using (Fin.rev_lt_rev.mpr h₄)
    · intro p _; simp [f,reflectY]
    · intro p _; simp [f,reflectY]
  rw [he,rising_card]
  have h₁ : x.2.rev.val = otherSide x.2 := by rw [Fin.val_rev,otherSide]; omega
  have h₂ : otherSide x.2.rev = x.2.val := by rw [otherSide,Fin.val_rev]; omega
  simp only [reflectY,h₁,h₂]

def opposite (x : Point n) := (univ : Finset (Point n × Point n)).filter fun p =>
  serial p.1 < serial x ∧ serial x < serial p.2 ∧ det x p.1 p.2 = 0

theorem mem_opposite : (y,z) ∈ opposite x ↔
    serial y < serial x ∧ serial x < serial z ∧ det x y z = 0 := by simp [opposite]

theorem opposite_card (x : Point n) : crossPairs x = (opposite x).card := by
  rw [cross_sum,← card_sigma]
  have aux (y z : Point n) :
      y ∈ behind x (univ.erase x) ∧ z ∈ ahead x (punctured x y) ↔ (y,z) ∈ opposite x := by
    simp only [behind,ahead,mem_filter,mem_erase,mem_univ,and_true,on_line,mem_opposite]
    exact ⟨fun h => ⟨h.1.2,h.2.2,h.2.1.2⟩,fun h =>
      ⟨⟨fun e => h.1.ne (congrArg serial e),h.1⟩,
      ⟨fun e => h.2.1.ne (congrArg serial e.symm),h.2.2⟩,h.2.1⟩⟩
  refine card_bij' (fun p _ => (p.1,p.2)) (fun p _ => ⟨p.1,p.2⟩) ?_ ?_ ?_ ?_
  · exact fun p hp => (aux _ _).mp (mem_sigma.mp hp)
  · exact fun p hp => mem_sigma.mpr ((aux _ _).mpr hp)
  · intros; rfl
  · intros; rfl

theorem serial_order : serial y < serial x ↔
    y.1 < x.1 ∨ (y.1 = x.1 ∧ y.2 < x.2) := by
  have hl (a b : Point n) (h : a.1 < b.1) : serial a < serial b := by
    have he := mul_le_mul_of_nonneg_left (show (a.1.val:ℤ)+1 ≤ b.1.val by omega)
      (Int.natCast_nonneg n)
    have ha : (a.2.val:ℤ) < n := by exact_mod_cast a.2.isLt
    unfold serial
    linarith [Int.natCast_nonneg b.2.val]
  rcases lt_trichotomy y.1 x.1 with h|h|h
  · simp [h,hl y x h]
  · simp [serial,h]
  · simp [not_lt.mpr (hl x y h).le,not_lt.mpr h.le,h.ne']

def vertical (x : Point n) := (Iio x.2 ×ˢ Ioi x.2).image
  (fun p => ((x.1,p.1),(x.1,p.2)))
def horizontal (x : Point n) := (Iio x.1 ×ˢ Ioi x.1).image
  (fun p => ((p.1,x.2),(p.2,x.2)))

theorem mem_vertical : (y,z) ∈ vertical x ↔
    y.1 = x.1 ∧ z.1 = x.1 ∧ y.2 < x.2 ∧ x.2 < z.2 := by
  constructor
  · intro h
    obtain ⟨⟨i,j⟩,hm,he⟩ := mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨rfl,rfl,mem_Iio.mp (mem_product.mp hm).1,mem_Ioi.mp (mem_product.mp hm).2⟩
  · rintro ⟨h,g,hl,hr⟩
    exact mem_image.mpr ⟨(y.2,z.2),mem_product.mpr ⟨mem_Iio.mpr hl,mem_Ioi.mpr hr⟩,
      Prod.ext (Prod.ext h.symm rfl) (Prod.ext g.symm rfl)⟩

theorem mem_horizontal : (y,z) ∈ horizontal x ↔
    y.2 = x.2 ∧ z.2 = x.2 ∧ y.1 < x.1 ∧ x.1 < z.1 := by
  constructor
  · intro h
    obtain ⟨⟨i,j⟩,hm,he⟩ := mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨rfl,rfl,mem_Iio.mp (mem_product.mp hm).1,mem_Ioi.mp (mem_product.mp hm).2⟩
  · rintro ⟨h,g,hl,hr⟩
    exact mem_image.mpr ⟨(y.1,z.1),mem_product.mpr ⟨mem_Iio.mpr hl,mem_Ioi.mpr hr⟩,
      Prod.ext (Prod.ext rfl h.symm) (Prod.ext rfl g.symm)⟩

theorem split_opposite (x : Point n) :
    opposite x = (vertical x ∪ horizontal x) ∪ (rising x ∪ falling x) := by
  ext ⟨y,z⟩
  simp only [mem_opposite,mem_union,mem_vertical,mem_horizontal,mem_rising,mem_falling,
    serial_order]
  constructor
  · rintro ⟨hl,hr,hd⟩
    have he := hd
    unfold det at he
    by_cases h : y.1 = x.1
    · have hp : (y.2.val:ℤ)-x.2.val ≠ 0 := by omega
      rw [h,sub_self,zero_mul,zero_sub,neg_eq_zero] at he
      have := (mul_eq_zero.mp he).resolve_left hp
      exact Or.inl (Or.inl (by omega))
    by_cases g : z.1 = x.1
    · have hp : (y.1.val:ℤ)-x.1.val ≠ 0 := by omega
      rw [g,sub_self,mul_zero,sub_zero] at he
      have := (mul_eq_zero.mp he).resolve_left hp
      omega
    have hy : (y.1.val:ℤ)-x.1.val < 0 := by omega
    have hz : 0 < (z.1.val:ℤ)-x.1.val := by omega
    have eq := sub_eq_zero.mp he
    rcases lt_trichotomy y.2 x.2 with h₂|h₂|h₂
    · have h₀ := mul_neg_of_neg_of_pos (show (y.2.val:ℤ)-x.2.val < 0 by omega) hz
      rw [← eq] at h₀
      have h₁ := pos_of_mul_neg_right h₀ hy.le
      exact Or.inr (Or.inl ⟨by omega,by omega,h₂,by omega,hd⟩)
    · rw [h₂,sub_self,zero_mul] at eq
      have := (mul_eq_zero.mp eq).resolve_left hy.ne
      exact Or.inl (Or.inr (by omega))
    · have h₀ := mul_pos (show 0 < (y.2.val:ℤ)-x.2.val by omega) hz
      rw [← eq] at h₀
      have h₁ := neg_of_mul_pos_right h₀ hy.le
      exact Or.inr (Or.inr ⟨by omega,by omega,h₂,by omega,hd⟩)
  · rintro ((⟨h,g,hl,hr⟩|⟨h,g,hl,hr⟩)|(⟨hl,hr,_,_,hd⟩|⟨hl,hr,_,_,hd⟩))
    · exact ⟨Or.inr ⟨h,hl⟩,Or.inr ⟨g.symm,hr⟩,by simp [det,h,g]⟩
    · exact ⟨Or.inl hl,Or.inl hr,by simp [det,h,g]⟩
    · exact ⟨Or.inl hl,Or.inl hr,hd⟩
    · exact ⟨Or.inl hl,Or.inl hr,hd⟩

theorem cross_exact (x : Point n) : (crossPairs x:ℝ) = oppositeModel x := by
  have hv : (vertical x).card = x.2.val * otherSide x.2 := by
    rw [vertical,card_image_of_injective _ (by
      intro p q h
      exact Prod.ext (congrArg (fun t => t.1.2) h) (congrArg (fun t => t.2.2) h)),
      card_product,Fin.card_Iio,Fin.card_Ioi,otherSide]
  have hh : (horizontal x).card = x.1.val * otherSide x.1 := by
    rw [horizontal,card_image_of_injective _ (by
      intro p q h
      exact Prod.ext (congrArg (fun t => t.1.1) h) (congrArg (fun t => t.2.1) h)),
      card_product,Fin.card_Iio,Fin.card_Ioi,otherSide]
  have h₁ : Disjoint (vertical x) (horizontal x) := by
    apply disjoint_left.mpr
    rintro ⟨y,z⟩ h g
    rw [mem_vertical] at h
    rw [mem_horizontal] at g
    omega
  have h₂ : Disjoint (rising x) (falling x) := by
    apply disjoint_left.mpr
    rintro ⟨y,z⟩ h g
    rw [mem_rising] at h
    rw [mem_falling] at g
    omega
  have h₃ : Disjoint (vertical x ∪ horizontal x) (rising x ∪ falling x) := by
    apply disjoint_left.mpr
    rintro ⟨y,z⟩ h g
    rw [mem_union,mem_vertical,mem_horizontal] at h
    rw [mem_union,mem_rising,mem_falling] at g
    omega
  rw [opposite_card,split_opposite,card_union_of_disjoint h₃,card_union_of_disjoint h₁,
    card_union_of_disjoint h₂,hv,hh]
  push_cast
  rw [rising_card,falling_card,oppositeModel]

variable {N : ℕ → ℕ} {t v : ℝ}

theorem cross_limit (hN : Tendsto N atTop atTop) (x : ∀ i, Point (N i))
    (ht : 0 < t) (hv : v ∈ Set.Ioo (0:ℝ) 1)
    (ha : Tendsto (fun i => depthScale (N i) (x i).1.val) atTop (𝓝 t))
    (hb : Tendsto (fun i => unitCoord (x i).2) atTop (𝓝 v)) :
    Tendsto (fun i => (crossPairs (x i):ℝ)/(N i:ℝ)^2)
      atTop (𝓝 (v*(1-v)+(6/π^2)*t)) := by
  simp_rw [cross_exact]
  exact model_limit hN x ht hv ha hb

theorem layer_degree_limit (hN : Tendsto N atTop atTop) (x : ∀ i, Point (N i))
    (ht : 0 < t) (hv : v ∈ Set.Ioo (0:ℝ) 1)
    (ha : Tendsto (fun i => depthScale (N i) (x i).1.val) atTop (𝓝 t))
    (hb : Tendsto (fun i => unitCoord (x i).2) atTop (𝓝 v)) :
    Tendsto (fun i => (siteDegree (x i):ℝ)/(N i:ℝ)^2 - (6/π^2)*Real.log (N i:ℝ))
      atTop (𝓝 (edgeD v + v*(1-v)+(6/π^2)*t)) := by
  rw [add_assoc]
  apply ((edge_same_ray x hN (depth_small hN ha).1 hb).add (cross_limit hN x ht hv ha hb)).congr
  intro i
  ring

end
end Conditioning.Square
