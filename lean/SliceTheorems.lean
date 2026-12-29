import SliceConstant
import Mathlib.Algebra.Group.ForwardDiff

/-! The two finite bounds in the notation of the manuscript. -/
namespace SliceLaw
open Finset SliceTree
noncomputable section

theorem delta_eq (q k : ℕ) (g : ℕ → ℝ) :
    delta q k g = (fwdDiff 1)^[q] g k := by
  rw [delta,fwdDiff_iter_eq_sum_shift]
  refine sum_bij' (fun i _ => q-i) (fun i _ => q-i) ?_ ?_ ?_ ?_ ?_
  · intro i _
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le q i))
  · intro i _
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le q i))
  · intro i hi
    have := mem_range.mp hi
    change q-(q-i) = i
    omega
  · intro i hi
    have := mem_range.mp hi
    change q-(q-i) = i
    omega
  intro i hi
  dsimp only
  have le := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [Nat.choose_symm le,show q-(q-i)=i by omega,smul_eq_mul,mul_one,
      show k+(q-i)=k+q-i by omega,zsmul_eq_mul]
  push_cast
  rfl

theorem nodes_eq (r q : ℕ) : nodes r q = ∑ i ∈ range q, r^(i+1) := by
  induction q with
  | zero => simp [nodes]
  | succ q ih =>
    rw [nodes,ih,sum_range_succ',mul_sum,add_comm]
    simp only [pow_succ',pow_zero,mul_one]

theorem rho_eq {l a q s : ℕ} (h : a+s ≤ l) (hq : q ≤ a) :
    rho l a q s = (a.descFactorial q : ℝ) * (l-a).descFactorial s /
      l.descFactorial (q+s) := by
  have ident : (l-s-q).choose (a-q) * l.descFactorial (q+s) =
      l.choose a * a.descFactorial q * (l-a).descFactorial s := by
    apply Nat.eq_of_mul_eq_mul_left
      (Nat.mul_pos (Nat.factorial_pos (a-q)) (Nat.factorial_pos (l-a-s)))
    calc
      _ = ((l-s-q).choose (a-q) * (a-q).factorial * ((l-s-q)-(a-q)).factorial)
            * l.descFactorial (q+s) := by
          rw [show l-s-q-(a-q)=l-a-s by omega]; ring
      _ = l.factorial := by
          rw [Nat.choose_mul_factorial_mul_factorial (by omega),
            show l-s-q=l-(q+s) by omega,Nat.factorial_mul_descFactorial (by omega)]
      _ = l.choose a * ((a-q).factorial * a.descFactorial q) *
            ((l-a-s).factorial * (l-a).descFactorial s) := by
          rw [Nat.factorial_mul_descFactorial hq,
            Nat.factorial_mul_descFactorial (show s ≤ l-a by omega),
            Nat.choose_mul_factorial_mul_factorial (by omega)]
      _ = _ := by ring
  have b := pos_choose (by omega : a ≤ l)
  have c : 0 < (l.descFactorial (q+s) : ℝ) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (Nat.choose_pos (by omega : q+s ≤ l))
  rw [rho,mul_comm,← div_eq_mul_inv,div_eq_div_iff b.ne' c.ne']
  rw [mul_comm _ (l.choose a : ℝ),← mul_assoc]
  exact_mod_cast ident

variable {α β : Type*} [DecidableEq α] [Fintype β]

/-- Equation (1.2), with the probability and tree bounds expanded. -/
theorem theorem_one_two (V : Finset α) (A : β → Finset α) (W : β → Finset (Finset α))
    {s r k d q l : ℕ} (hs : ∀ i, (A i).card ≤ s)
    (hr : ∀ i, ∀ e ∈ W i, e.card ≤ r)
    (hd : d ≤ k) (hk : k+q ≤ V.card) (ha : k+q-d+s ≤ l) (hl : l ≤ k+q) :
    let a := k+q-d
    let p := (a.descFactorial q : ℝ) * (l-a).descFactorial s / l.descFactorial (q+s)
    (∑ T : Finset β, |(fwdDiff 1)^[q] (atom V (observe A W) T) k|) ≤
      (2:ℝ)^q / l.choose q * ((↑(s + ∑ i ∈ range q, r^(i+1)) : ℝ) / p)^q *
      avg V d (fun S => ((observe A W S).card : ℝ)^q) := by
  have bd := rooted_bound V A W hs hr hd hk ha hl
  simp only [variation,delta_eq,factor,nodes_eq,rho_eq ha (show q ≤ k+q-d by omega)] at bd
  rw [mul_comm ((l.choose q : ℝ)⁻¹) (2^q),← div_eq_mul_inv] at bd
  exact bd

/-- Theorem 1.1, with an explicit choice of C(q,r). -/
theorem theorem_one_one [Fintype α] (V : Finset α) (H : Finset (Finset α))
    {r k d q : ℕ} (hr : ∀ e ∈ H, e.card ≤ r+1) (hp : 0 < q)
    (hd : 0 < d) (hdk : d ≤ k) (hk : k+q ≤ V.card) :
    (∑ T : Finset α, |(fwdDiff 1)^[q] (atom V (isolates H) T) k|) ≤
      (4 * (q:ℝ) * ↑(1 + ∑ i ∈ range q, r^(i+1)) * (2 * (q:ℝ))^q)^q *
      ((↑(k+q) : ℝ) / ((d:ℝ) * ↑(k+q-d)))^q *
      avg V d (fun S => ((isolates H S).card : ℝ)^q) := by
  simpa only [variation,delta_eq,constant,nodes_eq] using earlier_moment V H hr hp hd hdk hk

end
end SliceLaw
