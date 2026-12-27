import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Conditional noise inequalities for Section 18. One bit for each
possible noise site, with the plant treated as fixed. -/
namespace PlantCentre
open Finset Real
noncomputable section

/-- Finite cube, enumerating coordinates from the head. -/
def Cube : ℕ → Type
  | 0 => Unit
  | n+1 => Bool × Cube n

def avg (p : ℝ) : (n : ℕ) → (Cube n → ℝ) → ℝ
  | 0, f => f ()
  | n+1, f => (1-p)*avg p n (fun s => f (false,s)) +
                 p*avg p n (fun s => f (true,s))

def variance (p : ℝ) (n : ℕ) (f : Cube n → ℝ) : ℝ :=
  avg p n (fun s => (f s)^2) - (avg p n f)^2

/-- Pointwise sum of squared changes on deleting each present site. -/
def loss : (n : ℕ) → (Cube n → ℝ) → Cube n → ℝ
  | 0, _, _ => 0
  | n+1, f, (b,s) => loss n (fun t => f (b,t)) s +
      if b then (f (true,s)-f (false,s))^2 else 0

theorem avg_add (p : ℝ) (n : ℕ) (f g : Cube n → ℝ) :
    avg p n (fun s => f s + g s) = avg p n f + avg p n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [avg]
    rw [ih (fun s => f (false,s)) (fun s => g (false,s)),
        ih (fun s => f (true,s)) (fun s => g (true,s))]
    ring

theorem avg_sub (p : ℝ) (n : ℕ) (f g : Cube n → ℝ) :
    avg p n (fun s => f s - g s) = avg p n f - avg p n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [avg]
    rw [ih (fun s => f (false,s)) (fun s => g (false,s)),
        ih (fun s => f (true,s)) (fun s => g (true,s))]
    ring

theorem split_var (p : ℝ) (n : ℕ) (f : Cube (n+1) → ℝ) :
    let a := fun s : Cube n => f (false,s)
    let b := fun s : Cube n => f (true,s)
    variance p (n+1) f = (1-p)*variance p n a + p*variance p n b +
      p*(1-p)*(avg p n b - avg p n a)^2 := by
  dsimp only [variance]
  simp only [avg]
  ring

theorem nonneg_var (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (n : ℕ) (f : Cube n → ℝ) :
    0 ≤ variance p n f := by
  induction n with
  | zero => simp [variance,avg]
  | succ n ih =>
    rw [split_var]
    have h := sub_nonneg.mpr hp'
    exact add_nonneg (add_nonneg (mul_nonneg h (ih _)) (mul_nonneg hp (ih _)))
      (mul_nonneg (mul_nonneg hp h) (sq_nonneg _))

theorem split_loss (p : ℝ) (n : ℕ) (f : Cube (n+1) → ℝ) :
    let a := fun s : Cube n => f (false,s)
    let b := fun s : Cube n => f (true,s)
    avg p (n+1) (loss (n+1) f) =
      (1-p)*avg p n (loss n a) + p*avg p n (loss n b) +
      p*avg p n (fun s => (b s-a s)^2) := by
  dsimp only
  rw [avg]
  simp only [loss, Bool.false_eq_true, if_false, if_true, add_zero]
  rw [avg_add p n (loss n (fun s => f (true,s)))
    (fun s => (f (true,s)-f (false,s))^2)]
  ring

/-- Product variance bound in Section 18, with the exact factor 1-p. -/
theorem deletion_variance (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (n : ℕ) (f : Cube n → ℝ) :
    variance p n f ≤ (1-p)*avg p n (loss n f) := by
  induction n with
  | zero => simp [variance,avg,loss]
  | succ n ih =>
    let a := fun s : Cube n => f (false,s)
    let b := fun s : Cube n => f (true,s)
    have h := sub_nonneg.mpr hp'
    have e := nonneg_var p hp hp' n (fun s => b s-a s)
    rw [variance,avg_sub p n b a] at e
    rw [split_var,split_loss]
    dsimp only
    dsimp only [a,b] at *
    linarith only [mul_le_mul_of_nonneg_left (ih (fun s => f (false,s))) h,
      mul_le_mul_of_nonneg_left (ih (fun s => f (true,s))) hp,
      mul_nonneg (mul_nonneg hp h) e]

def auxLog (t : ℝ) := 1-t^2+2*t*log t

theorem deriv_auxLog (t : ℝ) (ht : 0 < t) :
    HasDerivAt auxLog (2*(log t + 1 - t)) t := by
  have hi : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
  have h := ((hi.pow 2).const_sub 1).add ((hi.const_mul 2).mul (hasDerivAt_log ht.ne'))
  convert h using 1
  field_simp
  ring

theorem auxLog_nonneg (t : ℝ) (ht : 0 < t) (hu : t ≤ 1) : 0 ≤ auxLog t := by
  rcases hu.eq_or_lt with he|hl
  · simp [he, auxLog]
  have v : ∃ c ∈ Set.Ioo t 1, 2*(log c+1-c) = (auxLog 1-auxLog t)/(1-t) := by
    apply exists_hasDerivAt_eq_slope auxLog (fun c => 2*(log c+1-c)) hl
    · exact fun x hx => (deriv_auxLog x (ht.trans_le hx.1)).continuousAt.continuousWithinAt
    · exact fun x hx => deriv_auxLog x (ht.trans hx.1)
  obtain ⟨c,hc,e⟩ := v
  have h : 2*(log c+1-c) ≤ 0 := by linarith [log_le_sub_one_of_pos (ht.trans hc.1)]
  rw [eq_div_iff (sub_pos.mpr hl).ne'] at e
  have h' := mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr hu)
  rw [e] at h'
  have h1 : auxLog 1 = 0 := by simp [auxLog]
  linarith

/-- Log deletion cost on a site of noise probability q, including q=0. -/
theorem log_square (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    q * (-log q)^2 ≤ (1-q)^2 := by
  rcases h0.eq_or_lt with h|h
  · simp [← h]
  have t := auxLog_nonneg (√q) (sqrt_pos.2 h) (sqrt_le_one.2 h1)
  rw [auxLog, sq_sqrt h0, log_sqrt h0] at t
  have b : √q * (-log q) ≤ 1-q := by linarith only [t]
  have hq : 0 ≤ √q * (-log q) :=
    mul_nonneg (sqrt_nonneg _) (neg_nonneg.mpr (log_nonpos h0 h1))
  have e := pow_le_pow_left₀ hq b 2
  rwa [mul_pow,sq_sqrt h0] at e

variable {ι Ω : Type*} [Fintype ι] [Fintype Ω]

theorem reverse_second (q : ι → ℝ) (h0 : ∀ i, 0 ≤ q i)
    (h1 : ∀ i, q i ≤ 1) (k : ℝ) (hk : ∑ i, (1-q i) = k) :
    ∑ i, q i * (-log (q i))^2 ≤ k := by
  rw [← hk]
  refine sum_le_sum fun i _ => (log_square _ (h0 i) (h1 i)).trans ?_
  nlinarith only [mul_nonneg (h0 i) (sub_nonneg.mpr (h1 i))]

theorem reverse_mean (q : ι → ℝ) (k : ℝ) (hk : ∑ i, (1-q i) = k) :
    ∑ i, q i * (-log (q i)) = k - ∑ i, (1-q i + q i * log (q i)) := by
  rw [← hk, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- Two independent trajectories at fixed plant, with masses w. -/
theorem pair_difference (w f : Ω → ℝ) (hw : ∑ i, w i = 1) :
    (∑ i, ∑ j, w i * w j * (f i - f j)^2) =
    2 * ((∑ i, w i * (f i)^2) - (∑ i, w i*f i)^2) := by
  have h (i : Ω) :
      (∑ j, w i * w j * (f i-f j)^2) =
      w i*(f i)^2 - 2*(w i*f i)*(∑ j, w j*f j) + w i*(∑ j, w j*(f j)^2) := by
    calc
      _ = ∑ j, (w i*(f i)^2*w j - 2*(w i*f i)*(w j*f j) + w i*(w j*(f j)^2)) :=
        sum_congr rfl fun j _ => by ring
      _ = _ := by rw [sum_add_distrib,sum_sub_distrib,← mul_sum,hw,mul_one,← mul_sum,← mul_sum]
  simp only [h, sum_add_distrib, sum_sub_distrib]
  rw [← sum_mul,← mul_sum,← sum_mul,hw]
  ring

/-- The finite same-plant joint success probability. The inner masses
are the noise law for each plant. Indicators may be replaced by scores. -/
theorem same_plant (p : ι → ℝ) (w h : ι → Ω → ℝ) :
    (∑ i, p i * ∑ a, ∑ b, w i a*w i b*(h i a*h i b)) =
    ∑ i, p i * (∑ a, w i a*h i a)^2 := by
  refine sum_congr rfl fun i _ => ?_
  congr 1
  rw [sq, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun b _ => by ring

theorem half_height (p r : ι → ℝ) (hp : ∑ i, p i = 1) :
    (∑ i, p i*(r i-1/2)^2) =
    (∑ i, p i*(r i)^2) - (∑ i, p i*r i) + 1/4 := by
  calc
    _ = ∑ i, (p i*(r i)^2 - p i*r i + p i*(1/4)) :=
      sum_congr rfl fun i _ => by ring
    _ = _ := by rw [sum_add_distrib,sum_sub_distrib,← sum_mul,hp,one_mul]

theorem score_transfer (k p m t h s : ℝ) :
    (k+m*p) + (h-p*s) = (k+t) + (h-t) - p*(s-m) := by ring

end
end PlantCentre
