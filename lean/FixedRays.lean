import SlopePairs

/-! One index set for the lines on all boards. -/
namespace Conditioning.Square
open Finset Real Filter Topology RandomGrid
noncomputable section
open scoped Classical

abbrev Ray := {v : ℤ × ℤ // IsCoprime v.1 v.2 ∧ (0 < v.1 ∨ v.1 = 0 ∧ 0 < v.2)}

theorem ray_exists {a b : ℤ} (h : a ≠ 0 ∨ b ≠ 0) :
    ∃ v : Ray, v.val.1*b = v.val.2*a := by
  let g := a.gcd b
  have hg : 0 < g := Nat.pos_of_ne_zero (by
    intro he
    obtain ⟨h₁,h₂⟩ := Int.gcd_eq_zero_iff.mp he
    omega)
  have hp : (g:ℤ) ≠ 0 := by positivity
  have hd : (g:ℤ) ∣ a := Int.gcd_dvd_left
  have he : (g:ℤ) ∣ b := Int.gcd_dvd_right
  let u := a/(g:ℤ)
  let w := b/(g:ℤ)
  have hc : IsCoprime u w := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    change Nat.Coprime u.natAbs w.natAbs
    simp only [u,w,Int.natAbs_ediv _ hp,hd,he,or_true,if_true,add_zero,Int.natAbs_natCast]
    exact Nat.coprime_div_gcd_div_gcd hg
  have hu : (g:ℤ)*u = a := Int.mul_ediv_cancel' hd
  have hw : (g:ℤ)*w = b := Int.mul_ediv_cancel' he
  have eq : u*b = w*a := by rw [← hu,← hw]; ring
  by_cases ho : 0 < u ∨ u = 0 ∧ 0 < w
  · exact ⟨⟨(u,w),hc,ho⟩,eq⟩
  · have hh : u ≠ 0 ∨ w ≠ 0 := by
      by_contra! bad
      rw [bad.1,mul_zero] at hu
      rw [bad.2,mul_zero] at hw
      omega
    exact ⟨⟨(-u,-w),hc.neg_left.neg_right,by dsimp; omega⟩,by dsimp; linarith⟩

theorem ray_multiple (v : Ray) {a b : ℤ} (h : v.val.1*b = v.val.2*a) :
    ∃ k : ℤ, a = k*v.val.1 ∧ b = k*v.val.2 := by
  obtain ⟨r,s,he⟩ := v.property.1
  refine ⟨r*a+s*b,?_,?_⟩
  · linear_combination -a*he - s*h
  · linear_combination -b*he + r*h

theorem ray_unique (v w : Ray) (h : v.val.1*w.val.2 = v.val.2*w.val.1) : v = w := by
  obtain ⟨k,h₁,h₂⟩ := ray_multiple v h
  have hk := w.property.1.isUnit_of_dvd' (show k ∣ w.val.1 from ⟨_,h₁⟩) ⟨_,h₂⟩
  rcases Int.isUnit_iff.mp hk with rfl|rfl
  · rw [one_mul] at h₁ h₂
    exact Subtype.ext (Prod.ext h₁.symm h₂.symm)
  · rw [neg_one_mul] at h₁ h₂
    have hv := v.property.2
    have hw := w.property.2
    omega

variable {n : ℕ} {x y z : Point n}

def rayBlock (x : Point n) (v : Ray) :=
  univ.filter fun y : Point n => y ≠ x ∧
    v.val.1*((y.2.val:ℤ)-x.2.val) = v.val.2*((y.1.val:ℤ)-x.1.val)

theorem ray_mem (v : Ray) : y ∈ rayBlock x v ↔ y ≠ x ∧
    v.val.1*((y.2.val:ℤ)-x.2.val) = v.val.2*((y.1.val:ℤ)-x.1.val) := by
  simp [rayBlock]

theorem ray_step (v : Ray) (hy : y ∈ rayBlock x v) :
    ∃ k : ℤ, k ≠ 0 ∧ (y.1.val:ℤ)-x.1.val = k*v.val.1 ∧
      (y.2.val:ℤ)-x.2.val = k*v.val.2 := by
  obtain ⟨h,he⟩ := (ray_mem v).mp hy
  obtain ⟨k,h₁,h₂⟩ := ray_multiple v he
  refine ⟨k,?_,h₁,h₂⟩
  rintro rfl
  rw [zero_mul] at h₁ h₂
  exact h (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

theorem ray_line (v : Ray) (hy : y ∈ rayBlock x v) : rayBlock x v = punctured x y := by
  obtain ⟨k,hk,h₁,h₂⟩ := ray_step v hy
  ext z
  rw [ray_mem,on_line,det,h₁,h₂,mul_assoc,mul_assoc,← mul_sub,mul_eq_zero,
    or_iff_right hk,sub_eq_zero]

theorem ray_shared {v w : Ray} (hv : y ∈ rayBlock x v) (hw : y ∈ rayBlock x w) :
    v = w := by
  obtain ⟨k,hk,h₁,h₂⟩ := ray_step w hw
  have he := ((ray_mem v).mp hv).2
  rw [h₁,h₂] at he
  apply ray_unique
  apply mul_left_cancel₀ hk
  linear_combination he

theorem ray_rep {L : Finset (Point n)} (hL : L ∈ linesAt x) :
    ∃ v : Ray, rayBlock x v = L := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hL
  have hn := (mem_erase.mp hy).1
  obtain ⟨v,hv⟩ := ray_exists (a := (y.1.val:ℤ)-x.1.val) (b := (y.2.val:ℤ)-x.2.val)
    (by by_contra! h; exact hn (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))
  exact ⟨v,ray_line v ((ray_mem v).mpr ⟨hn,hv⟩)⟩

theorem ray_sum (x : Point n) (f : ℕ → ℝ) (hf : f 0 = 0) :
    (∑ L ∈ linesAt x, f L.card) = ∑' v : Ray, f (rayBlock x v).card := by
  let idx := fun L : Finset (Point n) =>
    if h : L ∈ linesAt x then (ray_rep h).choose
    else (⟨(1,0),⟨1,0,by norm_num⟩,by simp⟩ : Ray)
  have he (L : Finset (Point n)) (hl : L ∈ linesAt x) : rayBlock x (idx L) = L := by
    simp only [idx,dif_pos hl]
    exact (ray_rep hl).choose_spec
  have hi : Set.InjOn idx ↑(linesAt x) := by
    intro L hl K hk h
    rw [← he L hl,← he K hk,h]
  rw [tsum_eq_sum (s := (linesAt x).image idx) (fun v hv => by
    have hem : rayBlock x v = ∅ := by
      apply eq_empty_of_forall_not_mem
      intro y hy
      have hL : rayBlock x v ∈ linesAt x := by
        rw [ray_line v hy]
        exact mem_image_of_mem _ (mem_erase.mpr ⟨((ray_mem v).mp hy).1,mem_univ _⟩)
      apply hv
      exact mem_image.mpr ⟨_,hL,ray_shared (by rw [he _ hL]; exact hy) hy⟩
    rw [hem,card_empty,hf]),sum_image hi]
  exact sum_congr rfl fun L hL => by rw [he _ hL]

def room (i : Fin n) (d : ℤ) : ℕ :=
  if 0 < d then otherSide i / d.natAbs else if d < 0 then i.val / d.natAbs else n

def reach (x : Point n) (a b : ℤ) := min (room x.1 a) (room x.2 b)

def Fits (i : Fin n) (d t : ℤ) := ∃ j : Fin n, (j.val:ℤ)-i.val = t*d

theorem fit_interval (i : Fin n) (d t : ℤ) :
    Fits i d t ↔ 0 ≤ (i.val:ℤ)+t*d ∧ (i.val:ℤ)+t*d < n := by
  constructor
  · rintro ⟨j,hj⟩
    omega
  · intro h
    exact ⟨⟨((i.val:ℤ)+t*d).toNat,by omega⟩,by dsimp; omega⟩

theorem room_le (i : Fin n) (d : ℤ) : room i d ≤ n := by
  unfold room otherSide
  split_ifs
  · exact (Nat.div_le_self _ _).trans (by omega)
  · exact (Nat.div_le_self _ _).trans i.isLt.le
  · exact le_rfl

theorem room_mul (i : Fin n) (d : ℤ) : room i d * d.natAbs ≤ n := by
  unfold room otherSide
  split_ifs
  · exact (Nat.div_mul_le_self _ _).trans (by omega)
  · exact (Nat.div_mul_le_self _ _).trans i.isLt.le
  · rw [show d = 0 by omega]; simp

theorem room_iff (i : Fin n) (d : ℤ) (k : ℕ) :
    k ≤ room i d ↔ k ≤ n ∧ Fits i d k := by
  have hle := room_le i d
  rw [fit_interval]
  rcases lt_trichotomy 0 d with h|h|h
  · have he : (d.natAbs:ℤ) = d := by omega
    have hp : 0 < d.natAbs := by omega
    have hm : (↑(k*d.natAbs:ℕ):ℤ) = (k:ℤ)*d := by rw [Nat.cast_mul,he]
    simp only [room,if_pos h,Nat.le_div_iff_mul_le hp,otherSide] at hle ⊢
    have hh : k ≤ k*d.natAbs := Nat.le_mul_of_pos_right _ hp
    omega
  · subst d
    simp [room,i.isLt]
  · have he : (d.natAbs:ℤ) = -d := by omega
    have hp : 0 < d.natAbs := by omega
    have hm : (↑(k*d.natAbs:ℕ):ℤ) = -((k:ℤ)*d) := by rw [Nat.cast_mul,he,mul_neg]
    simp only [room,if_neg (not_lt.mpr h.le),if_pos h,Nat.le_div_iff_mul_le hp]
    have hh : k ≤ k*d.natAbs := Nat.le_mul_of_pos_right _ hp
    omega

theorem step_le (i : Fin n) {d t : ℤ} (hd : d ≠ 0) (h : Fits i d t) : t.natAbs ≤ n := by
  obtain ⟨j,hj⟩ := h
  have h₁ := Nat.le_mul_of_pos_right t.natAbs (Int.natAbs_pos.mpr hd)
  rw [← Int.natAbs_mul,← hj] at h₁
  omega

theorem step_interval (x : Point n) (v : Ray) (t : ℤ) :
    t ∈ Icc (-(reach x (-v.val.1) (-v.val.2):ℤ)) (reach x v.val.1 v.val.2:ℤ) ↔
      Fits x.1 v.val.1 t ∧ Fits x.2 v.val.2 t := by
  have hle (h : Fits x.1 v.val.1 t ∧ Fits x.2 v.val.2 t) : t.natAbs ≤ n := by
    rcases v.property.2 with h'|h'
    · exact step_le _ h'.ne' h.1
    · exact step_le _ h'.2.ne' h.2
  rw [mem_Icc]
  by_cases ht : 0 ≤ t
  · have he (d : ℤ) (i : Fin n) : t.toNat ≤ room i d ↔ t.toNat ≤ n ∧ Fits i d t := by
      rw [room_iff,Int.toNat_of_nonneg ht]
    have h : t ≤ (reach x v.val.1 v.val.2:ℤ) ↔ t.toNat ≤ reach x v.val.1 v.val.2 := by omega
    rw [h,reach,reach,le_min_iff,he,he]
    constructor
    · exact fun a => ⟨a.2.1.2,a.2.2.2⟩
    · intro a
      have := hle a
      exact ⟨by omega,⟨by omega,a.1⟩,by omega,a.2⟩
  · have he (d : ℤ) (i : Fin n) : (-t).toNat ≤ room i (-d) ↔
        (-t).toNat ≤ n ∧ Fits i d t := by
      rw [room_iff,Int.toNat_of_nonneg (by omega)]
      simp only [Fits,neg_mul_neg]
    have h : -(reach x (-v.val.1) (-v.val.2):ℤ) ≤ t ↔
        (-t).toNat ≤ reach x (-v.val.1) (-v.val.2) := by omega
    rw [h,reach,reach,le_min_iff,he,he]
    constructor
    · exact fun a => ⟨a.1.1.2,a.1.2.2⟩
    · intro a
      have := hle a
      exact ⟨⟨⟨by omega,a.1⟩,by omega,a.2⟩,by omega⟩

theorem ray_card (x : Point n) (v : Ray) :
    (rayBlock x v).card = reach x (-v.val.1) (-v.val.2) + reach x v.val.1 v.val.2 := by
  let T := Icc (-(reach x (-v.val.1) (-v.val.2):ℤ)) (reach x v.val.1 v.val.2:ℤ)
  have hc : (T.erase 0).card = reach x (-v.val.1) (-v.val.2) + reach x v.val.1 v.val.2 := by
    have h : (0:ℤ) ∈ T := mem_Icc.mpr ⟨by omega,by omega⟩
    rw [card_erase_of_mem h]
    unfold T
    rw [Int.card_Icc]
    omega
  have ex (t : ℤ) (ht : t ∈ T.erase 0) :
      ∃ y : Point n, y ∈ rayBlock x v ∧
        (y.1.val:ℤ)-x.1.val = t*v.val.1 ∧ (y.2.val:ℤ)-x.2.val = t*v.val.2 := by
    obtain ⟨hne,hm⟩ := mem_erase.mp ht
    obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := (step_interval x v t).mp hm
    refine ⟨(i,j),(ray_mem v).mpr ⟨?_,?_⟩,hi,hj⟩
    · intro h
      have h₁ : i = x.1 := congrArg Prod.fst h
      have h₂ : j = x.2 := congrArg Prod.snd h
      rw [h₁,sub_self] at hi
      rw [h₂,sub_self] at hj
      have ha := (mul_eq_zero.mp hi.symm).resolve_left hne
      have hb := (mul_eq_zero.mp hj.symm).resolve_left hne
      have := v.property.2
      omega
    · dsimp only
      rw [hi,hj]
      ring
  choose f hf h₁ h₂ using ex
  rw [← hc]
  symm
  apply card_bij f hf
  · intro t ht k hk h
    rcases v.property.2 with hp|hp
    · have e := h₁ t ht
      rw [h,h₁ k hk] at e
      exact mul_right_cancel₀ hp.ne' e.symm
    · have e := h₂ t ht
      rw [h,h₂ k hk] at e
      exact mul_right_cancel₀ hp.2.ne' e.symm
  · intro y hy
    obtain ⟨k,hk,ha,hb⟩ := ray_step v hy
    have hm : k ∈ T.erase 0 := mem_erase.mpr ⟨hk,(step_interval x v k).mpr
      ⟨⟨y.1,ha⟩,y.2,hb⟩⟩
    refine ⟨k,hm,?_⟩
    have hi := (h₁ k hm).trans ha.symm
    have hj := (h₂ k hm).trans hb.symm
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

def rayHeight (v : Ray) := max v.val.1.natAbs v.val.2.natAbs

theorem height_positive (v : Ray) : 0 < rayHeight v := by
  have := v.property.2
  unfold rayHeight
  omega

theorem reach_mul (x : Point n) (a b : ℤ) :
    reach x a b * max a.natAbs b.natAbs ≤ n := by
  rcases le_total b.natAbs a.natAbs with h|h
  · rw [max_eq_left h]
    exact (Nat.mul_le_mul_right _ (min_le_left _ _)).trans (room_mul _ _)
  · rw [max_eq_right h]
    exact (Nat.mul_le_mul_right _ (min_le_right _ _)).trans (room_mul _ _)

theorem ray_bound (x : Point n) (v : Ray) :
    ((rayBlock x v).card:ℝ) / n ≤ 2/(rayHeight v:ℝ) := by
  have hn := Nat.zero_lt_of_lt x.1.isLt
  have hp := height_positive v
  have he := reach_mul x (-v.val.1) (-v.val.2)
  rw [Int.natAbs_neg,Int.natAbs_neg] at he
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h : (rayBlock x v).card * rayHeight v ≤ 2*n := by
    rw [ray_card,add_mul,two_mul]
    exact Nat.add_le_add he (reach_mul x _ _)
  exact_mod_cast h

def envelope (d : ℤ) : ℝ := 1/(↑(max 1 d.natAbs):ℝ)^((3:ℝ)/2)

theorem envelope_summable : Summable envelope := by
  have h := (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ)<3/2))
  rw [summable_int_iff_summable_nat_and_neg]
  have hm (k : ℕ) : max 1 (k+1) = k+1 := max_eq_right (by omega)
  constructor <;> apply (summable_nat_add_iff 1).mp <;>
    simpa only [envelope,Int.natAbs_neg,Int.natAbs_natCast,hm] using h

theorem height_summable : Summable (fun v : Ray => 1/(rayHeight v:ℝ)^3) := by
  have hn : 0 ≤ envelope := fun d => by unfold envelope; positivity
  have he := (envelope_summable.mul_of_nonneg envelope_summable hn hn).comp_injective
    (show Function.Injective (fun v : Ray => v.val) from Subtype.val_injective)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ he
  intro v
  have hp := height_positive v
  have hr : 0 < (rayHeight v:ℝ) := by positivity
  have ha : max 1 v.val.1.natAbs ≤ rayHeight v := max_le hp (le_max_left _ _)
  have hb : max 1 v.val.2.natAbs ≤ rayHeight v := max_le hp (le_max_right _ _)
  change _ ≤ envelope v.val.1 * envelope v.val.2
  unfold envelope
  rw [div_mul_div_comm,one_mul]
  apply one_div_le_one_div_of_le (by positivity)
  have eq : (rayHeight v:ℝ)^3 =
      (rayHeight v:ℝ)^((3:ℝ)/2) * (rayHeight v:ℝ)^((3:ℝ)/2) := by
    rw [← Real.rpow_add hr,show (3:ℝ)/2+3/2 = ↑(3:ℕ) by norm_num,Real.rpow_natCast]
  rw [eq]
  exact mul_le_mul (Real.rpow_le_rpow (by positivity) (by exact_mod_cast ha) (by norm_num))
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hb) (by norm_num))
    (by positivity) (by positivity)

end
end Conditioning.Square
