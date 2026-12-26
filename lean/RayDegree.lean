import GridMoment
import Mathlib.Data.Nat.Totient

/-! The same-ray contribution to the degree at a grid site. -/
namespace Conditioning.Square
open Finset RandomGrid
variable {n : ℕ} {x y z : Point n}

def serial (x : Point n) : ℤ := (n:ℤ) * x.1.val + x.2.val

theorem serial_injective : Function.Injective (serial (n := n)) := by
  intro a b he
  unfold serial at he
  have ha : (a.2.val:ℤ) < n := by exact_mod_cast a.2.isLt
  have hb : (b.2.val:ℤ) < n := by exact_mod_cast b.2.isLt
  have h : (a.1.val:ℤ) = b.1.val := by
    rcases lt_trichotomy (a.1.val:ℤ) b.1.val with h|h|h
    · have hm := mul_le_mul_of_nonneg_left (show (a.1.val:ℤ)+1 ≤ b.1.val by omega)
        (Int.natCast_nonneg n)
      linarith [Int.natCast_nonneg b.2.val]
    · exact h
    · have hm := mul_le_mul_of_nonneg_left (show (b.1.val:ℤ)+1 ≤ a.1.val by omega)
        (Int.natCast_nonneg n)
      linarith [Int.natCast_nonneg a.2.val]
  rw [h] at he
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

def steps (x z : Point n) := Int.gcd ((z.1.val:ℤ)-x.1.val) ((z.2.val:ℤ)-x.2.val)

theorem steps_pos (hz : z ≠ x) : 0 < steps x z := by
  apply Nat.pos_of_ne_zero
  intro h
  obtain ⟨h₁,h₂⟩ := Int.gcd_eq_zero_iff.mp h
  exact hz (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

def middle (x z : Point n) := (punctured x z).filter fun y =>
  (serial x < serial y ∧ serial y < serial z) ∨
  (serial z < serial y ∧ serial y < serial x)

theorem interpolate (a b : Fin n) {g t : ℤ} (ht : t ∈ Ioo 0 g)
    (hd : g ∣ (b.val:ℤ)-a.val) :
    ∃ c : Fin n, g*((c.val:ℤ)-a.val) = t*((b.val:ℤ)-a.val) := by
  obtain ⟨u,hu⟩ := hd
  obtain ⟨h₁,h₂⟩ := mem_Ioo.mp ht
  have h : 0 ≤ (a.val:ℤ)+t*u ∧ (a.val:ℤ)+t*u < n := by
    rcases le_total 0 u with hp|hp
    · have h₃ := mul_nonneg h₁.le hp
      have h₄ := mul_le_mul_of_nonneg_right h₂.le hp
      omega
    · have h₃ := mul_nonpos_of_nonneg_of_nonpos h₁.le hp
      have h₄ := mul_le_mul_of_nonpos_right h₂.le hp
      omega
  refine ⟨⟨((a.val:ℤ)+t*u).toNat,by omega⟩,?_⟩
  simp only [Int.toNat_of_nonneg h.1,hu]
  ring

theorem order_step {a b c g t : ℤ} (hg : 0 < g) (hne : a ≠ c)
    (he : g*(b-a) = t*(c-a)) :
    ((a < b ∧ b < c) ∨ (c < b ∧ b < a)) ↔ t ∈ Ioo 0 g := by
  rw [mem_Ioo]
  have h' : g*(c-b) = (g-t)*(c-a) := by linear_combination -he
  rcases lt_or_gt_of_ne hne with h|h
  · have h₁ := mul_pos_iff_of_pos_left hg (b := b-a)
    have h₂ := mul_pos_iff_of_pos_left hg (b := c-b)
    rw [he,mul_pos_iff_of_pos_right (sub_pos.mpr h)] at h₁
    rw [h',mul_pos_iff_of_pos_right (sub_pos.mpr h)] at h₂
    omega
  · have h₁ := mul_pos_iff_of_pos_left hg (b := a-b)
    have h₂ := mul_pos_iff_of_pos_left hg (b := b-c)
    rw [show g*(a-b) = t*(a-c) by linear_combination -he,
      mul_pos_iff_of_pos_right (sub_pos.mpr h)] at h₁
    rw [show g*(b-c) = (g-t)*(a-c) by linear_combination -h',
      mul_pos_iff_of_pos_right (sub_pos.mpr h)] at h₂
    omega

def stepIndex (x z y : Point n) : ℤ :=
  let a := (z.1.val:ℤ)-x.1.val
  let b := (z.2.val:ℤ)-x.2.val
  a.gcdA b * ((y.1.val:ℤ)-x.1.val) + a.gcdB b * ((y.2.val:ℤ)-x.2.val)

theorem step_identity (hd : det x z y = 0) :
    (steps x z:ℤ)*(serial y-serial x) = stepIndex x z y*(serial z-serial x) := by
  let a := (z.1.val:ℤ)-x.1.val
  let b := (z.2.val:ℤ)-x.2.val
  unfold steps serial stepIndex
  rw [Int.gcd_eq_gcd_ab]
  unfold det at hd
  dsimp [a,b]
  linear_combination (a.gcdA b - a.gcdB b * (n:ℤ)) * hd

theorem middle_card (hz : z ≠ x) : (middle x z).card = steps x z - 1 := by
  have hg : 0 < (steps x z:ℤ) := by exact_mod_cast steps_pos hz
  have he : serial x ≠ serial z := fun h => hz (serial_injective h.symm)
  have hcard : (Ioo (0:ℤ) (steps x z)).card = steps x z - 1 := by
    rw [Int.card_Ioo]; omega
  rw [← hcard]
  apply card_bij (fun y _ => stepIndex x z y)
  · intro y hy
    obtain ⟨hy,ho⟩ := mem_filter.mp hy
    exact (order_step hg he (step_identity (on_line.mp hy).2)).mp ho
  · intro y hy w hw h
    have h₁ := step_identity (on_line.mp (mem_filter.mp hy).1).2
    have h₂ := step_identity (on_line.mp (mem_filter.mp hw).1).2
    rw [h] at h₁
    exact serial_injective (sub_left_inj.mp (mul_left_cancel₀ hg.ne' (h₁.trans h₂.symm)))
  · intro t ht
    obtain ⟨i,hi⟩ := interpolate x.1 z.1 ht Int.gcd_dvd_left
    obtain ⟨j,hj⟩ := interpolate x.2 z.2 ht Int.gcd_dvd_right
    let y : Point n := (i,j)
    have hs : (steps x z:ℤ)*(serial y-serial x) = t*(serial z-serial x) := by
      unfold serial
      dsimp [y]
      linear_combination (n:ℤ)*hi + hj
    have ho := (order_step hg he hs).mpr ht
    have hd : det x z y = 0 := by
      apply (mul_eq_zero.mp (show (steps x z:ℤ) * det x z y = 0 from by
        unfold det
        dsimp [y]
        linear_combination ((z.1.val:ℤ)-x.1.val)*hj - ((z.2.val:ℤ)-x.2.val)*hi)).resolve_left hg.ne'
    have hy : y ≠ x := by intro h; rw [h] at ho; omega
    exact ⟨y,mem_filter.mpr ⟨on_line.mpr ⟨hy,hd⟩,ho⟩,
      mul_right_cancel₀ (sub_ne_zero.mpr he.symm) ((step_identity hd).symm.trans hs)⟩

theorem rank_pairs {α : Type*} [DecidableEq α] (f : α → ℤ) (hf : Function.Injective f)
    (S : Finset α) :
    (∑ z ∈ S, (S.filter (fun y => f y < f z)).card) = S.card.choose 2 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · simp [h]
    obtain ⟨z,hz,hmax⟩ := exists_max_image S f h
    have he : S.filter (fun y => f y < f z) = S.erase z := by
      ext y
      rw [mem_filter,mem_erase]
      exact ⟨fun hh => ⟨fun e => (ne_of_lt hh.2) (congrArg f e),hh.1⟩,
        fun hh => ⟨hh.2,lt_of_le_of_ne (hmax y hh.2) (fun e => hh.1 (hf e))⟩⟩
    have hsum : (∑ w ∈ S.erase z, (S.filter (fun y => f y < f w)).card) =
        (S.erase z).card.choose 2 := by
      refine Eq.trans ?_ (ih _ (erase_ssubset hz))
      apply sum_congr rfl
      intro w hw
      have hw' := hmax w (mem_erase.mp hw).2
      congr 1
      ext y
      by_cases hy : y = z <;> simp [hy,not_lt.mpr hw']
    rw [← add_sum_erase _ _ hz,he,hsum]
    conv => rhs; rw [← card_erase_add_one hz]
    rw [Nat.choose_succ_succ,Nat.choose_one_right]

def ahead (x : Point n) (L : Finset (Point n)) := L.filter fun y => serial x < serial y
def behind (x : Point n) (L : Finset (Point n)) := L.filter fun y => serial y < serial x

theorem split_line {L : Finset (Point n)} (hl : L ∈ linesAt x) (f : Point n → ℕ) :
    ∑ z ∈ L, f z = (∑ z ∈ ahead x L, f z) + ∑ z ∈ behind x L, f z := by
  have eq : behind x L = L.filter fun y => ¬ serial x < serial y := by
    ext y
    simp only [behind,mem_filter]
    apply and_congr_right
    intro hy
    have h : y ≠ x := by
      obtain ⟨w,_,rfl⟩ := mem_image.mp hl
      exact (on_line.mp hy).1
    have he : serial y ≠ serial x := fun e => h (serial_injective e)
    omega
  rw [eq,ahead,sum_filter_add_sum_filter_not]

theorem ray_pairs {L : Finset (Point n)} (hl : L ∈ linesAt x) :
    (∑ z ∈ L, (middle x z).card) =
      (ahead x L).card.choose 2 + (behind x L).card.choose 2 := by
  rw [split_line hl,← rank_pairs serial serial_injective,
    ← rank_pairs (fun y : Point n => -serial y)
      (fun _ _ e => serial_injective (neg_injective e))]
  congr 1
  · apply sum_congr rfl
    intro z hz
    obtain ⟨hz,ho⟩ := mem_filter.mp hz
    unfold middle
    rw [← line_unique hl hz]
    congr 1
    ext y
    simp only [ahead,mem_filter]
    rw [and_assoc]
    exact and_congr_right fun _ => by omega
  · apply sum_congr rfl
    intro z hz
    obtain ⟨hz,ho⟩ := mem_filter.mp hz
    unfold middle
    rw [← line_unique hl hz]
    congr 1
    ext y
    simp only [behind,mem_filter,neg_lt_neg_iff]
    rw [and_assoc]
    exact and_congr_right fun _ => by omega

theorem choose_split (a b : ℕ) :
    (a+b).choose 2 = a.choose 2 + b.choose 2 + a*b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, Nat.choose_succ_succ, Nat.choose_succ_succ b, ih,
      Nat.choose_one_right,Nat.choose_one_right,Nat.mul_succ]
    ring

def crossPairs (x : Point n) :=
  ∑ L ∈ linesAt x, (ahead x L).card * (behind x L).card

theorem degree_gcd (x : Point n) :
    siteDegree x = crossPairs x + ∑ z ∈ univ.erase x, (steps x z - 1) := by
  obtain ⟨he,hd⟩ := partition x
  have hm : (∑ z ∈ univ.erase x, (steps x z - 1)) =
      ∑ z ∈ univ.erase x, (middle x z).card :=
    sum_congr rfl fun z hz => (middle_card (mem_erase.mp hz).1).symm
  rw [hm,← he,sum_biUnion (by intro A ha B hb hne; exact hd A ha B hb hne),
    siteDegree,crossPairs,← sum_add_distrib]
  apply sum_congr rfl
  intro L hl
  have hs := split_line hl (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] at hs
  change _ = _ + ∑ z ∈ L, (middle x z).card
  rw [ray_pairs hl,hs,choose_split,add_comm (_ * _)]

theorem steps_lt (x z : Point n) : steps x z < n := by
  let a := (z.1.val:ℤ)-x.1.val
  let b := (z.2.val:ℤ)-x.2.val
  change Nat.gcd a.natAbs b.natAbs < n
  by_cases h : a = 0
  · rw [h,Int.natAbs_zero,Nat.gcd_zero_left]
    unfold b
    omega
  · have hp : 0 < a.natAbs := by omega
    have hlt : a.natAbs < n := by unfold a; omega
    exact lt_of_le_of_lt (Nat.le_of_dvd hp (Nat.gcd_dvd_left _ _)) hlt

theorem totient_steps (hz : z ≠ x) :
    steps x z - 1 = ∑ d ∈ Icc 2 n, if d ∣ steps x z then d.totient else 0 := by
  have hp := steps_pos hz
  have hl := steps_lt x z
  have h : (Icc 2 n).filter (fun d => d ∣ steps x z) = (steps x z).divisors.erase 1 := by
    ext d
    simp only [mem_filter,mem_Icc,mem_erase,Nat.mem_divisors]
    constructor
    · rintro ⟨⟨h,_⟩,hd⟩
      exact ⟨by omega,hd,hp.ne'⟩
    · rintro ⟨hne,hd,_⟩
      have := Nat.le_of_dvd hp hd
      have := Nat.pos_of_dvd_of_pos hd hp
      exact ⟨by omega,hd⟩
  rw [← sum_filter,h]
  have he := sum_erase_add (steps x z).divisors Nat.totient
    (Nat.mem_divisors.mpr ⟨one_dvd _,hp.ne'⟩)
  rw [Nat.sum_totient,Nat.totient_one] at he
  omega

def residues (d : ℕ) (i : Fin n) := univ.filter fun j : Fin n => Nat.ModEq d i.val j.val

theorem residues_iff (d : ℕ) :
    d ∣ steps x z ↔ z ∈ residues d x.1 ×ˢ residues d x.2 := by
  simp only [mem_product,residues,mem_filter,mem_univ,true_and,Nat.modEq_iff_dvd]
  rw [← Int.natCast_dvd_natCast,steps]
  exact ⟨fun h => ⟨h.trans Int.gcd_dvd_left,h.trans Int.gcd_dvd_right⟩,
    fun h => Int.dvd_coe_gcd h.1 h.2⟩

theorem degree_totient (x : Point n) :
    siteDegree x = crossPairs x + ∑ d ∈ Icc 2 n,
      d.totient * ((residues d x.1).card * (residues d x.2).card - 1) := by
  rw [degree_gcd]
  congr 1
  have he : (∑ z ∈ univ.erase x, (steps x z - 1)) =
      ∑ z ∈ univ.erase x, ∑ d ∈ Icc 2 n, if d ∣ steps x z then d.totient else 0 :=
    sum_congr rfl fun z hz => totient_steps (mem_erase.mp hz).1
  rw [he,sum_comm]
  apply sum_congr rfl
  intro d _
  have hf : (univ.erase x).filter (fun z => d ∣ steps x z) =
      (residues d x.1 ×ˢ residues d x.2).erase x := by
    ext z
    simp only [mem_filter,mem_erase,mem_univ,and_true,residues_iff]
  have hx : x ∈ residues d x.1 ×ˢ residues d x.2 := by
    simp [residues,Nat.ModEq]
  rw [← sum_filter,hf,sum_const,card_erase_of_mem hx,card_product,nsmul_eq_mul,
    Nat.cast_id,mul_comm]

theorem residue_bounds (i : Fin n) {d : ℕ} (hd : 0 < d) :
    n / d ≤ (residues d i).card ∧ (residues d i).card ≤ n / d + 1 := by
  constructor
  · have h (j : Fin (n/d)) : i.val % d + d*j.val < n := by
      have h₁ := Nat.mul_le_mul_left d j.isLt
      rw [Nat.mul_succ] at h₁
      have h₂ := Nat.mod_lt i.val hd
      have h₃ := Nat.mul_div_le n d
      omega
    let f := fun j : Fin (n/d) => (⟨i.val % d + d*j.val,h j⟩ : Fin n)
    have hf : Set.MapsTo f ↑(univ : Finset (Fin (n/d))) ↑(residues d i) := by
      intro j _
      exact mem_filter.mpr ⟨mem_univ _,by simp [f,Nat.ModEq,Nat.add_mul_mod_self_left]⟩
    have hi : Set.InjOn f ↑(univ : Finset (Fin (n/d))) := by
      intro j _ k _ he
      exact Fin.ext (Nat.mul_left_cancel hd (Nat.add_left_cancel (congrArg Fin.val he)))
    simpa using card_le_card_of_injOn f hf hi
  · let f := fun j : Fin n => j.val / d
    have hf : Set.MapsTo f ↑(residues d i) ↑(range (n/d+1)) :=
      fun j _ => mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right j.isLt.le))
    have hi : Set.InjOn f ↑(residues d i) := by
      intro j hj k hk he
      have h₁ : i.val % d = j.val % d := (mem_filter.mp hj).2
      have h₂ : i.val % d = k.val % d := (mem_filter.mp hk).2
      change j.val/d = k.val/d at he
      apply Fin.ext
      calc
        _ = j.val % d + d*(j.val/d) := (Nat.mod_add_div _ _).symm
        _ = k.val % d + d*(k.val/d) := by rw [← h₁,← h₂,he]
        _ = _ := Nat.mod_add_div _ _
    simpa using card_le_card_of_injOn f hf hi

theorem residue_real (i : Fin n) {d : ℕ} (hd : 0 < d) :
    (n:ℝ)/d-1 ≤ (residues d i).card ∧ ((residues d i).card:ℝ) ≤ (n:ℝ)/d+1 := by
  obtain ⟨hl,hu⟩ := residue_bounds i hd
  constructor
  · rw [sub_le_iff_le_add,div_le_iff₀ (by positivity : (0:ℝ) < d)]
    have h := Nat.mul_le_mul_left d hl
    have h₁ := Nat.mod_lt n hd
    have h₂ := Nat.mod_add_div n d
    exact_mod_cast (show n ≤ ((residues d i).card+1)*d by rw [mul_comm,Nat.mul_succ]; omega)
  · exact (show ((residues d i).card:ℝ) ≤ ((n/d:ℕ):ℝ)+1 by exact_mod_cast hu).trans
      (add_le_add_right Nat.cast_div_le _)

theorem rectangle_error (x : Point n) {d : ℕ} (hd : 0 < d) (hn : d ≤ n) :
    |(((residues d x.1).card * (residues d x.2).card - 1 : ℕ) : ℝ) -
      ((n:ℝ)/d)^2| ≤ 2*((n:ℝ)/d) := by
  have h₀ : 1 ≤ n/d := (Nat.le_div_iff_mul_le hd).mpr (by simpa)
  have hp : 1 ≤ (residues d x.1).card * (residues d x.2).card :=
    Nat.mul_pos (h₀.trans (residue_bounds x.1 hd).1) (h₀.trans (residue_bounds x.2 hd).1)
  have hq : 0 ≤ (n:ℝ)/d-1 := sub_nonneg.mpr
    ((one_le_div (by positivity : (0:ℝ) < d)).mpr (by exact_mod_cast hn))
  obtain ⟨ha,hb⟩ := residue_real x.1 hd
  obtain ⟨hc,he⟩ := residue_real x.2 hd
  rw [Nat.cast_sub hp,Nat.cast_mul,Nat.cast_one,abs_le]
  constructor
  · linarith [mul_le_mul ha hc hq (by positivity)]
  · linarith [mul_le_mul hb he (by positivity) (by positivity)]

noncomputable def totientProfile (n : ℕ) :=
  ∑ d ∈ Icc 2 n, (d.totient:ℝ)/(d:ℝ)^2

theorem degree_error (x : Point n) :
    |(siteDegree x : ℝ) - crossPairs x - (n:ℝ)^2 * totientProfile n| ≤ 2*(n:ℝ)^2 := by
  rw [degree_totient,Nat.cast_add,add_sub_cancel_left,Nat.cast_sum,totientProfile,
    mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ Icc 2 n, 2*(n:ℝ) := by
      apply sum_le_sum
      intro d hd
      obtain ⟨hd,hn⟩ := mem_Icc.mp hd
      have hp : 0 < d := by omega
      rw [Nat.cast_mul,show (n:ℝ)^2 * ((d.totient:ℝ)/(d:ℝ)^2) =
        (d.totient:ℝ) * ((n:ℝ)/d)^2 by rw [div_pow]; ring,
        ← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      have ht : (d.totient:ℝ) ≤ d := by exact_mod_cast Nat.totient_le d
      refine (mul_le_mul ht (rectangle_error x hp hn) (abs_nonneg _) (by positivity)).trans_eq ?_
      field_simp
    _ ≤ 2*(n:ℝ)^2 := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Icc]
      have h : ((n+1-2:ℕ):ℝ) ≤ n := by exact_mod_cast (show n+1-2 ≤ n by omega)
      exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 2*(n:ℝ))).trans_eq (by ring)

theorem cross_sum (x : Point n) :
    crossPairs x = ∑ y ∈ behind x (univ.erase x), (ahead x (punctured x y)).card := by
  obtain ⟨he,hd⟩ := partition x
  rw [behind,sum_filter,← he,sum_biUnion (by intro A ha B hb hne; exact hd A ha B hb hne)]
  apply sum_congr rfl
  intro L hl
  change _ = ∑ y ∈ L, if serial y < serial x then (ahead x (punctured x y)).card else 0
  rw [← sum_filter]
  have hh := sum_const_nat (s := behind x L) (m := (ahead x L).card)
    (f := fun y => (ahead x (punctured x y)).card)
    (fun y hy => by dsimp; rw [← line_unique hl (mem_filter.mp hy).1])
  exact (mul_comm _ _).trans hh.symm

theorem left_order (hx : x.1.val = 0) :
    serial y < serial x ↔ y.1 = x.1 ∧ y.2 < x.2 := by
  simp only [serial,hx,Nat.cast_zero,mul_zero,zero_add]
  constructor
  · intro h
    have hy : y.1.val = 0 := by
      by_contra he
      have hm := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ y.1.val by omega)
        (Int.natCast_nonneg n)
      have hs : (x.2.val:ℤ) < n := by exact_mod_cast x.2.isLt
      linarith [Int.natCast_nonneg y.2.val]
    rw [hy,Nat.cast_zero,mul_zero,zero_add] at h
    exact ⟨Fin.ext (hy.trans hx.symm),by omega⟩
  · rintro ⟨he,h⟩
    rw [he,hx]
    simp
    exact h

theorem left_cross (hx : x.1.val = 0) :
    crossPairs x = x.2.val * (n-1-x.2.val) := by
  let col := fun j : Fin n => (x.1,j)
  have hi : Function.Injective col := fun _ _ h => congrArg Prod.snd h
  have hb : behind x (univ.erase x) = (Iio x.2).image col := by
    ext y
    rw [behind,mem_filter,mem_erase,left_order hx,mem_image]
    constructor
    · rintro ⟨_,h₁,h₂⟩
      exact ⟨y.2,mem_Iio.mpr h₂,Prod.ext h₁.symm rfl⟩
    · rintro ⟨j,hj,rfl⟩
      have h := mem_Iio.mp hj
      exact ⟨⟨fun e => h.ne (congrArg Prod.snd e),mem_univ _⟩,rfl,h⟩
  rw [cross_sum,hb,sum_image (fun _ _ _ _ e => hi e)]
  have ha (j : Fin n) (hj : j ∈ Iio x.2) :
      ahead x (punctured x (col j)) = (Ioi x.2).image col := by
    ext y
    rw [ahead,mem_filter,on_line,mem_image]
    constructor
    · rintro ⟨⟨_,hd⟩,hs⟩
      simp only [det,col,sub_self,zero_mul,zero_sub,neg_eq_zero] at hd
      have hne : (j.val:ℤ)-x.2.val ≠ 0 := by have := mem_Iio.mp hj; omega
      have he := (mul_eq_zero.mp hd).resolve_left hne
      have h₁ : y.1 = x.1 := Fin.ext (by omega)
      simp only [serial,h₁,add_lt_add_iff_left] at hs
      exact ⟨y.2,mem_Ioi.mpr (by omega),Prod.ext h₁.symm rfl⟩
    · rintro ⟨k,hk,rfl⟩
      have h := mem_Ioi.mp hk
      exact ⟨⟨fun e => h.ne (congrArg Prod.snd e.symm),by simp [det,col]⟩,
        by simpa [serial,col] using h⟩
  refine Eq.trans (sum_const_nat (m := n-1-x.2.val) ?_) (by rw [Fin.card_Iio])
  intro j hj
  rw [ha j hj,card_image_of_injective _ hi,Fin.card_Ioi]

theorem site_profile (x : Point n) {c : ℝ} (hc : 0 ≤ c) (hu : c/n ≤ 1/2) :
    |Real.log (siteProduct x (c/n)) + (c/n)^2 * crossPairs x + c^2 * totientProfile n|
      ≤ 12*c^3 + 2*c^2 := by
  have hn := Nat.zero_lt_of_lt x.1.isLt
  have hn' : 0 < (n:ℝ) := by positivity
  have hp : 0 ≤ c/n := by positivity
  have ht : |Real.log (siteProduct x (c/n)) + (c/n)^2 * siteDegree x| ≤ 12*c^3 := by
    rw [siteDegree,Nat.cast_sum]
    refine (block_abs (linesAt x) Finset.card hp hu).trans ?_
    refine (mul_le_mul_of_nonneg_left (grid_third x)
      (show 0 ≤ (2/3)*(c/n)^3 by positivity)).trans_eq ?_
    field_simp
    ring
  have hd := mul_le_mul_of_nonneg_left (degree_error x) (sq_nonneg (c/n))
  rw [← abs_of_nonneg (sq_nonneg (c/n)),← abs_mul,abs_of_nonneg (sq_nonneg (c/n)),
    show (c/n)^2 * (2*(n:ℝ)^2) = 2*c^2 by field_simp; ring] at hd
  have he : (c/n)^2 * ((siteDegree x:ℝ) - crossPairs x - (n:ℝ)^2 * totientProfile n) =
      (c/n)^2 * siteDegree x - (c/n)^2 * crossPairs x - c^2 * totientProfile n := by
    field_simp
    ring
  rw [he] at hd
  rw [abs_le] at ht hd ⊢
  constructor <;> linarith

theorem left_profile (hx : x.1.val = 0) {c : ℝ} (hc : 0 ≤ c) (hu : c/n ≤ 1/2) :
    |Real.log (siteProduct x (c/n)) + c^2 * totientProfile n|
      ≤ 12*c^3 + (9/4)*c^2 := by
  have hn := Nat.zero_lt_of_lt x.1.isLt
  have hn' : 0 < (n:ℝ) := by positivity
  have hm : (crossPairs x:ℝ) ≤ (n:ℝ)^2 / 4 := by
    rw [left_cross hx,Nat.cast_mul]
    have h : (x.2.val:ℝ) + ((n-1-x.2.val:ℕ):ℝ) ≤ n := by
      exact_mod_cast (show x.2.val + (n-1-x.2.val) ≤ n by omega)
    nlinarith [sq_nonneg ((x.2.val:ℝ) - ((n-1-x.2.val:ℕ):ℝ)),
      pow_le_pow_left₀ (by positivity) h 2]
  have hb := mul_le_mul_of_nonneg_left hm (sq_nonneg (c/n))
  rw [show (c/n)^2 * ((n:ℝ)^2 / 4) = c^2/4 by field_simp] at hb
  have hs := abs_le.mp (site_profile x hc hu)
  have hp : 0 ≤ (c/n)^2 * crossPairs x := by positivity
  rw [abs_le]
  constructor <;> linarith [sq_nonneg c]

end Conditioning.Square
