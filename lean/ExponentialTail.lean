import Truncation

namespace Conditioning
open Finset
variable {α : Type*} {v : Finset α} {m k T h₀ h₁ : ℕ} {p μ A δ e : ℝ}

/-- The factorial cancels before taking the worst case over levels. -/
theorem far_ratio (c : Center v p m) (hp : p ≤ 1/2) (hm : 0 < μ) (hk : k ≤ T) :
    farFactor v.card m k p μ ≤
      32 * Real.sqrt m * Real.exp (μ + T * Real.log (1+2*m/μ)) * poissonMass μ k := by
  let w := p/(1-p)
  let y := 1+2*m/μ
  have hw : 0 ≤ w := div_nonneg c.pos.le (sub_pos.mpr c.lt).le
  have hy : 1 ≤ y := le_add_of_nonneg_right (by positivity)
  have hy' : 0 < y := by linarith
  have fm : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have fn : (k.factorial : ℝ) * v.card.choose k ≤ (v.card : ℝ)^k := by
    exact_mod_cast (show k.factorial * v.card.choose k ≤ v.card^k by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow _ _)
  have key : (v.card : ℝ)*w ≤ y*μ := by
    unfold w y
    rw [← mul_div_assoc,c.mean,add_mul,div_mul_cancel₀ _ hm.ne']
    have q : (m : ℝ)/(1-p) ≤ 2*m := by
      apply (div_le_iff₀ (sub_pos.mpr c.lt)).mpr
      linarith [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) m)]
    linarith
  have h : (v.card.choose k : ℝ)*w^k ≤ y^T*(μ^k/(k.factorial : ℝ)) := by
    rw [← mul_div_assoc,le_div_iff₀ fm]
    have a := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hw) key k
    rw [mul_pow,mul_pow] at a
    linarith [mul_le_mul_of_nonneg_right fn (pow_nonneg hw k),
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hy hk) (pow_nonneg hm.le k)]
  have h' : μ^k/(k.factorial : ℝ) ≤ y^T*(μ^k/(k.factorial : ℝ)) :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ hy)
  have eq : Real.exp (μ + T * Real.log y) * poissonMass μ k =
      y^T*(μ^k/(k.factorial : ℝ)) := by
    unfold poissonMass
    rw [Real.exp_add,Real.exp_nat_mul,Real.exp_log hy',Real.exp_neg]
    field_simp
    ring
  change _ ≤ 32 * Real.sqrt m * Real.exp (μ + T * Real.log y) * _
  rw [mul_assoc (32 * Real.sqrt m),eq]
  unfold farFactor
  change ((v.card.choose k : ℝ)*w^k + _) * _ ≤ _
  linarith [mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg m),
    mul_le_mul_of_nonneg_left h' (Real.sqrt_nonneg m)]

noncomputable def bandCost (m k h₀ : ℕ) (μ : ℝ) :=
  32 * Real.sqrt m * Real.exp (-(h₀ : ℝ)/2) * poissonMass μ k

theorem far_decay (c : Center v p m) (hp : p ≤ 1/2) (hm : 0 < μ) (hk : k ≤ T)
    (room : μ + T*Real.log (1+2*m/μ) + (h₀ : ℝ)/2 ≤ h₁)
    {q : ℝ} (tail : q ≤ Real.exp (-(h₁ : ℝ))) :
    farFactor v.card m k p μ * q ≤ bandCost m k h₀ μ := by
  have hp₀ := c.pos
  have hp₁ := sub_pos.mpr c.lt
  have hπ : 0 ≤ poissonMass μ k := by unfold poissonMass; positivity
  refine le_trans (mul_le_mul_of_nonneg_left tail (by unfold farFactor; positivity)) ?_
  refine le_trans (mul_le_mul_of_nonneg_right (far_ratio c hp hm hk) (by positivity)) ?_
  have hexp := Real.exp_le_exp.mpr (show μ + T*Real.log (1+2*m/μ) + -(h₁ : ℝ) ≤
    -(h₀ : ℝ)/2 by linarith)
  rw [Real.exp_add (μ + _)] at hexp
  unfold bandCost
  linarith [mul_le_mul_of_nonneg_left hexp
    (mul_nonneg (Real.sqrt_nonneg m) hπ)]

theorem mid_decay (m k n : ℕ) (hm : 0 < μ) (start : 1 ≤ h₀)
    (slope : 18*(A+4)*δ ≤ 1/4) {q : ℝ}
    (tail : q ≤ Real.exp (-(↑(h₀+n : ℕ) : ℝ))) :
    midFactor m k A μ (δ * (↑(h₀+(n+1) : ℕ) : ℝ)) * q ≤
      bandCost m k h₀ μ * (2/3)^n := by
  have hπ : 0 ≤ poissonMass μ k := by unfold poissonMass; positivity
  refine le_trans (mul_le_mul_of_nonneg_left tail (by unfold midFactor; positivity)) ?_
  have a : 1 ≤ (h₀ : ℝ) := by exact_mod_cast start
  have arg : (A+4)*(18*(δ*(↑(h₀+(n+1) : ℕ) : ℝ))) + -(↑(h₀+n : ℕ) : ℝ) ≤
      -(h₀ : ℝ)/2 + (n : ℝ)*(-1/2) := by
    simp only [Nat.cast_add,Nat.cast_one]
    linarith [mul_le_mul_of_nonneg_right slope (show 0 ≤ (h₀ : ℝ)+(n+1) by positivity),
      Nat.cast_nonneg (α := ℝ) n]
  have rate : Real.exp (-1/2) ≤ 2/3 := by
    rw [neg_div,Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (1/2)]
  have h := Real.exp_le_exp.mpr arg
  rw [Real.exp_add,Real.exp_add,Real.exp_nat_mul] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.exp_pos _).le rate n) (Real.exp_pos _).le)
  unfold midFactor bandCost
  linarith [mul_le_mul_of_nonneg_left h' (mul_nonneg (Real.sqrt_nonneg m) hπ)]

theorem total_cost (k : ℕ) (hm : 0 < μ)
    (small : 224 * Real.sqrt m * Real.exp (-(h₀ : ℝ)/2) ≤ e)
    {x : ℝ} (h : x ≤ bandCost m k h₀ μ) :
    x + 2*bandCost m k h₀ μ/(1-2/3) ≤ e * poissonMass μ k := by
  have hπ : 0 ≤ poissonMass μ k := by unfold poissonMass; positivity
  unfold bandCost at *
  rw [show (1:ℝ)-2/3 = 1/3 by norm_num]
  rw [one_div,div_inv_eq_mul]
  linarith [mul_le_mul_of_nonneg_right small hπ]

variable [DecidableEq α] (H : Finset (Finset α))

/-- All distributional hypotheses are on the ordinary Bernoulli sample.
The same constants cover every requested count at final size J. -/
structure TailWindow (v : Finset α) (hv : v.Nonempty) (m R J K T r h₀ h₁ : ℕ)
    (p μ A e δ : ℝ) : Prop where
  center : Center v p m
  sparse : p ≤ 1/2
  rank : ∀ f ∈ H, f.card ≤ r
  start : 1 ≤ T
  cover : K ≤ T
  room : K+T ≤ J
  fits : J+T ≤ v.card
  left : m ≤ J-K-T+R
  right : J+T ≤ m+R
  small : 2*(R : ℝ)*(R+1) ≤ m
  mean : 0 < μ
  scale : 1 ≤ A
  levels : (T : ℝ) ≤ A*μ
  error : 0 ≤ e
  tiny : e ≤ 1/16
  cut : (4+e)*μ ≤ (T+1 : ℝ)*e
  shift : 2*T*μ ≤ e*((↑(J-K-T : ℕ) : ℝ)+1)
  first : 1 ≤ h₀
  last : h₀ ≤ h₁
  delta : 0 ≤ δ
  slope : 18*(A+4)*δ ≤ 1/4
  scaled : A*(18*(δ*h₀)) ≤ μ/2
  plus : Real.exp (A*(18*(δ*h₀)))*(1+2*((R : ℝ)*(R+1)/m)) ≤ 1+e
  minus : A*(1+A)*(18*(δ*h₀))+(2*A)^r*(18*(δ*h₀))+2*((R : ℝ)*(R+1)/m) ≤ e
  localSmall : (1+8*r)*(δ*h₁) ≤ μ
  far : μ + T*Real.log (1+2*m/μ) + (h₀ : ℝ)/2 ≤ h₁
  cost : 224*Real.sqrt m*Real.exp (-(h₀ : ℝ)/2) ≤ e
  tail : ∀ h : ℕ, h₀ ≤ h → h ≤ h₁ →
    ordinaryTail H v hv p μ (δ*h) ≤ Real.exp (-(h : ℝ))

namespace TailWindow
variable {H} {hv : v.Nonempty} {R J K r i : ℕ}
variable (c : TailWindow H v hv m R J K T r h₀ h₁ p μ A e δ)
include c

noncomputable def inputs (hi : i ≤ K) :
    WindowInputs H v hv m R (J-i) T r p μ A e := by
  have hd := c.delta
  have hm := c.mean
  have he := c.error
  have ha : 0 ≤ A := by linarith [c.scale]
  have hr := c.room
  have h := c.last
  refine {
    center := c.center
    sparse := c.sparse
    rank := c.rank
    start := c.start
    room := by omega
    fits := by have := c.fits; omega
    left := by have := c.left; omega
    right := by have := c.right; omega
    small := c.small
    mean := hm
    scale := c.scale
    levels := c.levels
    error := he
    tiny := c.tiny
    N := h₁-h₀
    t := fun n => δ*(↑(h₀+n : ℕ) : ℝ)
    cutoff := δ*h₁
    first := ?_
    scaled := c.scaled
    loss := ?_
    plus := c.plus
    minus := c.minus
    far := ?_
    localSmall := ?_
    endpt := ?_
    M := fun k => bandCost m k h₀ μ
    ρ := 2/3
    pos := by intros; unfold bandCost poissonMass; positivity
    ratio := by norm_num
    decayRate := by norm_num
    decay := ?_
    cost := ?_
    shift := ?_ }
  · simp only [Nat.add_zero]
    exact le_trans (le_mul_of_one_le_left (by positivity) c.scale) c.scaled
  · simp only [Nat.add_zero]
    linarith [c.minus,c.tiny,show 0 ≤ A*(1+A)*(18*(δ*h₀)) by positivity,
      show 0 ≤ 2*((R : ℝ)*(R+1)/m) by positivity]
  · linarith [c.localSmall,show 0 ≤ (r : ℝ)*(δ*h₁) by positivity]
  · linarith [c.localSmall,show 0 ≤ δ*(h₁ : ℝ) by positivity]
  · rw [Nat.add_sub_of_le h]
    linarith [show 0 ≤ δ*(h₁ : ℝ) by positivity]
  · intro k _ n hn
    have := mem_range.mp hn
    exact mid_decay m k n hm c.first c.slope (c.tail _ (by omega) (by omega))
  · intro k hk
    exact total_cost k hm c.cost (far_decay c.center c.sparse hm hk c.far (c.tail h₁ h le_rfl))
  · have pi : 2*poissonMass μ 1 / Real.exp (-μ) = 2*μ := by
      simp only [poissonMass,pow_one,Nat.factorial_one,Nat.cast_one,div_one]
      field_simp
      ring
    rw [pi,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have ht : (↑(J-K-T : ℕ) : ℝ) ≤ ↑(J-i-T : ℕ) := by
      exact_mod_cast (show J-K-T ≤ J-i-T by omega)
    linarith [c.shift,mul_le_mul_of_nonneg_left ht he]

theorem fixed (hi : i ≤ K) :
    |voidMass H v (J-i) / Real.exp (-μ) - 1| ≤ 8*e ∧
    0 < levelProb H v J i ∧
    |levelProb H v J i / poissonMass μ i - 1| ≤ 11*e ∧
    (∑ d ∈ voidSets H v (J-i), |atom H v (J-i) i d / levelProb H v J i -
      1 / ((voidSets H v (J-i)).card : ℝ)|) ≤ 6*e := by
  have h := (c.inputs hi).conclusions c.cut (hi.trans c.cover)
  have := c.room
  rwa [Nat.sub_add_cancel (show i ≤ J by omega)] at h

end TailWindow

theorem centered_window (hv : v.Nonempty) {K r : ℕ}
    (c : Center v p m) (hp : p ≤ 1/2) (rank : ∀ f ∈ H, f.card ≤ r)
    (hm : 0 < μ) (he : 0 < e) (tiny : e ≤ 1/16)
    (ha : 1 ≤ A) (hcut : 4+e ≤ A*e) (haμ : 1 ≤ A*μ) (hk : (K : ℝ) ≤ A*μ)
    (width : 16*A^2*(μ^2/m) ≤ e/2)
    (first : 1 ≤ h₀) (last : h₀ ≤ h₁) (hd : 0 ≤ δ)
    (slope : 18*(A+4)*δ ≤ 1/4)
    (scaled : A*(18*(δ*h₀)) ≤ μ/2)
    (plus : Real.exp (A*(18*(δ*h₀)))*(1+e/2) ≤ 1+e)
    (minus : (A*(1+A)+(2*A)^r)*(18*(δ*h₀)) ≤ e/2)
    (localSmall : (1+8*r)*(δ*h₁) ≤ μ)
    (far : μ + A*μ*Real.log (1+2*m/μ) + (h₀ : ℝ)/2 ≤ h₁)
    (cost : 224*Real.sqrt m*Real.exp (-(h₀ : ℝ)/2) ≤ e)
    (tail : ∀ h : ℕ, h₀ ≤ h → h ≤ h₁ →
      ordinaryTail H v hv p μ (δ*h) ≤ Real.exp (-(h : ℝ))) :
    TailWindow H v hv m (2*⌊A*μ⌋₊) m K ⌊A*μ⌋₊ r h₀ h₁ p μ A e δ := by
  let T := ⌊A*μ⌋₊
  have ha' : 0 < A := by linarith
  have ht : 1 ≤ T := Nat.le_floor (by simpa using haμ)
  have ht' : (T : ℝ) ≤ A*μ := Nat.floor_le (by positivity)
  have cover : K ≤ T := Nat.le_floor hk
  have hpos : 0 < (m : ℝ) := by exact_mod_cast c.inside
  have hwide : 16*A^2*μ^2 ≤ e/2*m := by
    rw [← mul_div_assoc] at width
    exact (div_le_iff₀ hpos).mp width
  have sq := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) T) ht' 2
  have one : 1 ≤ (T : ℝ) := by exact_mod_cast ht
  have width' : 2*↑(2*T : ℕ)*((↑(2*T : ℕ) : ℝ)+1) ≤ e/2*m := by
    rw [Nat.cast_mul,Nat.cast_ofNat]
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) T) (sub_nonneg.mpr one)]
  have small : 2*↑(2*T : ℕ)*((↑(2*T : ℕ) : ℝ)+1) ≤ m := by
    linarith [mul_le_mul_of_nonneg_right tiny hpos.le]
  have half : 4*T ≤ m := by
    rw [Nat.cast_mul,Nat.cast_ofNat] at small
    exact_mod_cast (show 4*(T : ℝ) ≤ m by linarith [sq_nonneg (T : ℝ)])
  have cap : 2*m ≤ v.card := by
    have h := c.mean
    exact_mod_cast (show 2*(m : ℝ) ≤ v.card by
      linarith [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) v.card)])
  have eta : 2*(↑(2*T : ℕ)*((↑(2*T : ℕ) : ℝ)+1)/m) ≤ e/2 := by
    rw [← mul_div_assoc,div_le_iff₀ hpos]
    linarith
  change TailWindow H v hv m (2*T) m K T r h₀ h₁ p μ A e δ
  refine ⟨c,hp,rank,ht,cover,by omega,by omega,by omega,by omega,small,hm,ha,ht',
    he.le,tiny,?_,?_,first,last,hd,slope,scaled,?_,?_,localSmall,?_,cost,tail⟩
  · have h := Nat.lt_floor_add_one (A*μ)
    change A*μ < (T : ℝ)+1 at h
    linarith [mul_le_mul_of_nonneg_right hcut hm.le,mul_le_mul_of_nonneg_right h.le he.le]
  · have den : (m : ℝ) ≤ 2*↑(m-K-T : ℕ) := by
      exact_mod_cast (show m ≤ 2*(m-K-T) by omega)
    have h1 : (T : ℝ)*μ ≤ A^2*μ^2 := by
      linarith [mul_le_mul_of_nonneg_right ht' hm.le,
        mul_le_mul_of_nonneg_right (show A ≤ A^2 by nlinarith) (sq_nonneg μ)]
    linarith [mul_le_mul_of_nonneg_left den he.le,show 0 ≤ A^2*μ^2 by positivity]
  · exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl eta) (Real.exp_pos _).le).trans plus
  · linarith
  · have hl : 0 ≤ Real.log (1+2*m/μ) := Real.log_nonneg (by
      exact le_add_of_nonneg_right (by positivity))
    linarith [mul_le_mul_of_nonneg_right ht' hl]

open Filter Topology in
/-- The constants A and e are fixed before passing to the limit.
All distributional control is on the ordinary independent sample. -/
theorem centered_limit {ι : Type*} {l : Filter ι} {β : ι → Type*}
    [∀ n, DecidableEq (β n)] (G : ∀ n, Finset (Finset (β n))) (V : ∀ n, Finset (β n))
    (hv : ∀ n, (V n).Nonempty) (m K a b : ι → ℕ) (r : ℕ) (P M D : ι → ℝ)
    {u B : ℝ} (hu : 0 < u)
    (data : ∀ᶠ n in l, Center (V n) (P n) (m n) ∧ P n ≤ 1/2 ∧
      (∀ f ∈ G n, f.card ≤ r) ∧ u ≤ M n ∧ (K n : ℝ) ≤ B*M n ∧
      1 ≤ a n ∧ a n ≤ b n ∧ 0 ≤ D n ∧
      ∀ h : ℕ, a n ≤ h → h ≤ b n →
        ordinaryTail (G n) (V n) (hv n) (P n) (M n) (D n*h) ≤ Real.exp (-(h : ℝ)))
    (width : Tendsto (fun n => M n ^ 2 / m n) l (𝓝 0))
    (first : Tendsto (fun n => D n * a n) l (𝓝 0))
    (last : Tendsto (fun n => D n * b n / M n) l (𝓝 0))
    (cost : Tendsto (fun n => Real.sqrt (m n)*Real.exp (-(a n : ℝ)/2)) l (𝓝 0))
    (far : ∀ C : ℝ, 1 ≤ C → ∀ᶠ n in l,
      M n + C*M n*Real.log (1+2*m n/M n) + (a n : ℝ)/2 ≤ b n) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in l, ∀ i ≤ K n,
      0 < levelProb (G n) (V n) (m n) i ∧
      |levelProb (G n) (V n) (m n) i / poissonMass (M n) i - 1| < ε ∧
      (∑ d ∈ voidSets (G n) (V n) (m n-i),
        |atom (G n) (V n) (m n-i) i d / levelProb (G n) (V n) (m n) i -
          1 / ((voidSets (G n) (V n) (m n-i)).card : ℝ)|) < ε := by
  apply uniform_fixed_size G V hv m m K r P M
  intro ε hε
  let e := min ε (1/16)
  have he : 0 < e := lt_min hε (by norm_num)
  let A := max (max 1 B) (max ((4+e)/e) (1/u))
  have ha : 1 ≤ A := le_trans (le_max_left _ _) (le_max_left _ _)
  have ha' : 0 < A := by linarith
  have hB : B ≤ A := le_trans (le_max_right _ _) (le_max_left _ _)
  have hcut : 4+e ≤ A*e := (div_le_iff₀ he).mp
    (le_trans (le_max_left _ _) (le_max_right _ _))
  have hau : 1 ≤ A*u := (div_le_iff₀ hu).mp
    (le_trans (le_max_right _ _) (le_max_right _ _))
  have bound : ∀ C y : ℝ, 0 < y → ∀ᶠ n in l, C*(D n*a n) ≤ y := by
    intro C y hy
    have h := first.const_mul C
    rw [mul_zero] at h
    exact h.eventually (ge_mem_nhds hy)
  have hw := width.const_mul (16*A^2)
  have hl := last.const_mul (1+8*(r : ℝ))
  have hc := cost.const_mul 224
  rw [mul_zero] at hw hl hc
  have plus := (Real.continuous_exp.continuousAt.tendsto.comp
    (first.const_mul (A*18))).mul_const (1+e/2)
  rw [mul_zero,Real.exp_zero,one_mul] at plus
  filter_upwards [data,far A ha,hw.eventually (ge_mem_nhds (by positivity : 0 < e/2)),
    hl.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1)),hc.eventually (ge_mem_nhds he),
    bound (18*(A+4)) (1/4) (by norm_num),bound (A*18) (u/2) (by positivity),
    bound ((A*(1+A)+(2*A)^r)*18) (e/2) (by positivity),
    plus.eventually (ge_mem_nhds (by linarith : 1+e/2 < 1+e))]
    with n h hfar hw' hl' hc' slope scaled minus plus'
  obtain ⟨c,hp,rank,hmu,hk,ha0,hab,hd,tail⟩ := h
  simp only [Function.comp_apply] at plus'
  have hm := hu.trans_le hmu
  have h1 : 1 ≤ (a n : ℝ) := by exact_mod_cast ha0
  have w := centered_window (G n) (hv n) c hp rank hm he (min_le_right ε (1/16))
    ha hcut (hau.trans (mul_le_mul_of_nonneg_left hmu ha'.le))
    (hk.trans (mul_le_mul_of_nonneg_right hB hm.le)) hw' ha0 hab hd
    (by exact le_trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hd h1)
      (by positivity : 0 ≤ 18*(A+4))) slope)
    (by linarith) (by rwa [← mul_assoc A 18]) (by linarith)
    (by rw [← mul_div_assoc] at hl'; linarith [(div_le_iff₀ hm).mp hl'])
    hfar (by rwa [mul_assoc]) tail
  intro i hi
  have room := w.room
  exact ⟨by omega,_,_,A,e,min_le_left _ _,hi.trans w.cover,w.cut,⟨w.inputs hi⟩⟩

end Conditioning
