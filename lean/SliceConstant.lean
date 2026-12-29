import SliceLaw
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Choose.Bounds

/-! Explicit constants in the one-earlier-moment bound for isolates. -/
namespace SliceLaw
open Finset SliceTree
noncomputable section

theorem power_lower {n q : ℕ} (h : q ≤ n) :
    ((n : ℝ) / q)^q ≤ n.choose q := by
  induction q generalizing n with
  | zero => simp
  | succ q ih =>
    cases n with
    | zero => omega
    | succ n =>
      have le := Nat.le_of_succ_le_succ h
      have first : (((n+1 : ℕ) : ℝ) / (↑(q+1 : ℕ) : ℝ))^q ≤ n.choose q := by
        by_cases p : q = 0
        · simp [p]
        have b : (q:ℝ) ≤ n := by exact_mod_cast le
        have pos : 0 < (q:ℝ) := by positivity
        apply le_trans _ (ih le)
        apply pow_le_pow_left₀ (by positivity)
        rw [div_le_div_iff₀ (by positivity) pos]
        push_cast
        linarith
      rw [pow_succ]
      refine (mul_le_mul_of_nonneg_right first (by positivity)).trans ?_
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      exact_mod_cast (show n.choose q * (n+1) ≤ (n+1).choose (q+1)*(q+1) by
        rw [mul_comm (n.choose q),Nat.succ_mul_choose_eq])

theorem rho_one {l a q : ℕ} (h : a+1 ≤ l) (hq : q ≤ a) :
    rho l a q 1 = ((a.choose q : ℝ) / l.choose q) *
      ((↑(l-a) : ℝ) / ↑(l-q)) := by
  have e : (l-1-q).choose (a-q) * (l-q) = (l-q).choose (a-q) * (l-a) := by
    have he := Nat.choose_mul_succ_eq (l-1-q) (a-q)
    rw [show l-1-q+1=l-q by omega,show l-q-(a-q)=l-a by omega] at he
    exact he
  have v : (l-1-q).choose (a-q) * (l-q) * l.choose q =
      l.choose a * a.choose q * (l-a) := by
    rw [e,Nat.choose_mul (show a ≤ l by omega) hq]
    ring
  have c := pos_choose (by omega : a ≤ l)
  have d := pos_choose (by omega : q ≤ l)
  have b : 0 < (↑(l-q) : ℝ) := by exact_mod_cast (show 0 < l-q by omega)
  unfold rho
  have vc := congrArg (fun x : ℕ => (x : ℝ)) v
  push_cast at vc
  field_simp
  linear_combination vc

theorem pool_ratio {a d q : ℕ} (hp : 0 < q) (hq : q ≤ a) (hd : 0 < d) :
    (1:ℝ) / (2 * (2 * (q:ℝ))^q) * (d / (↑(a+d) : ℝ)) ≤
      rho (min (2*a) (a+d)) a q 1 := by
  let l := min (2*a) (a+d)
  have hl : a+1 ≤ l := by unfold l; omega
  have h2 : l ≤ 2*a := min_le_left _ _
  have h3 : l ≤ a+d := min_le_right _ _
  rw [rho_one hl hq]
  have p : 0 < (q:ℝ) := by positivity
  have lc := pos_choose (show q ≤ l by omega)
  have u : (1:ℝ) / (2 * (q:ℝ))^q ≤ (a.choose q : ℝ) / l.choose q := by
    rw [div_le_div_iff₀ (by positivity) lc,one_mul]
    calc
      _ ≤ (l:ℝ)^q := by exact_mod_cast Nat.choose_le_pow l q
      _ ≤ (2 * (a:ℝ))^q := pow_le_pow_left₀ (by positivity) (by exact_mod_cast h2) _
      _ = ((a:ℝ) / q)^q * (2 * (q:ℝ))^q := by
        rw [← mul_pow]; congr 1; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (power_lower hq) (by positivity)
  have b : 0 < (↑(l-q) : ℝ) := by exact_mod_cast (show 0 < l-q by omega)
  have v : (d:ℝ) / (2 * ↑(a+d)) ≤ (↑(l-a) : ℝ) / ↑(l-q) := by
    rw [div_le_div_iff₀ (by positivity) b]
    exact_mod_cast (show d * (l-q) ≤ (l-a) * (2*(a+d)) by
      rcases le_total a d with ad|da
      · rw [show l-a=a by omega]
        exact (Nat.mul_le_mul_left d (show l-q ≤ 2*a by omega)).trans (by nlinarith)
      · rw [show l-a=d by omega]
        exact Nat.mul_le_mul_left _ (by omega))
  refine le_trans ?_ (mul_le_mul u v (by positivity) (by positivity))
  exact le_of_eq (by ring)

def constant (r q : ℕ) : ℝ :=
  (4 * (q:ℝ) * ↑(1 + nodes r q) * (2 * (q:ℝ))^q)^q

theorem factor_le {a d q : ℕ} (hp : 0 < q) (hq : q ≤ a) (hd : 0 < d) (r : ℕ) :
    factor (min (2*a) (a+d)) a 1 r q ≤
      constant r q * ((↑(a+d) : ℝ) / ((d:ℝ) * a))^q := by
  let l := min (2*a) (a+d)
  have pa : 0 < (a:ℝ) := by exact_mod_cast hp.trans_le hq
  have pq : 0 < (q:ℝ) := by positivity
  have hl : a+1 ≤ l := by unfold l; omega
  have c : ((a:ℝ)/q)^q ≤ (l.choose q : ℝ) :=
    (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (by exact_mod_cast (show a ≤ l by omega)) pq.le) q).trans
      (power_lower (show q ≤ l by omega))
  have e := pool_ratio hp hq hd
  have pos := rho_pos hl hq
  have coef : (l.choose q : ℝ)⁻¹ ≤ (((a:ℝ) / q)^q)⁻¹ := by
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) c
  unfold factor
  refine (mul_le_mul
    (mul_le_mul_of_nonneg_right coef (by positivity))
    (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left
      (show (0:ℝ) ≤ ↑(1 + nodes r q) by positivity) (by positivity) e) q)
      (by positivity) (by positivity)).trans ?_
  unfold constant
  refine le_of_eq ?_
  rw [← inv_pow,← mul_pow,← mul_pow,← mul_pow]
  congr 1
  field_simp
  ring

/-- Theorem 1.1 with a concrete constant depending only on rank and order. -/
theorem earlier_moment {α : Type*} [Fintype α] [DecidableEq α]
    (V : Finset α) (H : Finset (Finset α)) {r k d q : ℕ}
    (hr : ∀ e ∈ H, e.card ≤ r+1) (hp : 0 < q)
    (hd : 0 < d) (hdk : d ≤ k) (hk : k+q ≤ V.card) :
    variation V (isolates H) q k ≤
      constant r q * ((↑(k+q) : ℝ) / ((d:ℝ) * ↑(k+q-d)))^q *
        avg V d (fun S => ((isolates H S).card : ℝ)^q) := by
  have hq : q ≤ k+q-d := by omega
  have hf := factor_le hp hq hd r
  rw [show k+q-d+d=k+q by omega] at hf
  exact (isolation_bound V H hr hdk hk
    (by omega : k+q-d+1 ≤ min (2*(k+q-d)) (k+q)) (min_le_right _ _)).trans
      (mul_le_mul_of_nonneg_right hf (by unfold avg; positivity))

end
end SliceLaw
