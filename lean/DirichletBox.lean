import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite certificate duality and the quantitative iteration in Section 20.
The matrix already includes the state weights. For reversible rates r use
c i j = ν i * r i j and d i = ν i * (b i - ∑ j, r i j).
The iteration denominator is also weighted by ν. -/
namespace DirichletBox
open Finset
noncomputable section

variable {ι : Type*} [Fintype ι]

def act (c : ι → ι → ℝ) (d x : ι → ℝ) (i : ι) :=
  d i * x i + ∑ j, c i j * x j

def lower (c : ι → ι → ℝ) (d x : ι → ℝ) := ∑ i, x i * act c d x i
def upper (c : ι → ι → ℝ) (d v : ι → ℝ) := ∑ i, max 0 (act c d v i / v i)
def Box (x : ι → ℝ) := ∀ i, 0 ≤ x i ∧ x i ≤ 1
def Pos (v : ι → ℝ) := ∀ i, 0 < v i

theorem edge_bound {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (x y : ℝ) :
    2 * (x * y) ≤ x^2 / u * v + y^2 / v * u := by
  field_simp
  apply (le_div_iff₀ (mul_pos hu hv)).2
  nlinarith [sq_nonneg (x*v-y*u)]

variable {c : ι → ι → ℝ} {d A x v : ι → ℝ}

theorem off_diagonal (hc : ∀ i j, 0 ≤ c i j) (hs : ∀ i j, c i j = c j i)
    (hv : Pos v) (x : ι → ℝ) :
    (∑ i, x i * ∑ j, c i j * x j) ≤ ∑ i, (x i)^2 / v i * ∑ j, c i j * v j := by
  have swap : (∑ i, ∑ j, c i j * ((x j)^2 / v j * v i)) =
      ∑ i, ∑ j, c i j * ((x i)^2 / v i * v j) := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs j i]
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 2)
  calc
    _ ≤ ∑ i, ∑ j, (c i j * ((x i)^2 / v i * v j) + c i j * ((x j)^2 / v j * v i)) := by
      simp only [mul_sum]
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      linarith only [mul_le_mul_of_nonneg_left (edge_bound (hv i) (hv j) (x i) (x j)) (hc i j)]
    _ = _ := by
      simp only [sum_add_distrib, swap, two_mul, mul_sum]
      congr 1 <;> exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem weak_duality (hc : ∀ i j, 0 ≤ c i j) (hs : ∀ i j, c i j = c j i)
    (hx : Box x) (hv : Pos v) (d : ι → ℝ) : lower c d x ≤ upper c d v := by
  calc
    _ = (∑ i, d i * (x i)^2) + ∑ i, x i * ∑ j, c i j * x j := by
      rw [lower, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by unfold act; ring
    _ ≤ (∑ i, d i * (x i)^2) + ∑ i, (x i)^2 / v i * ∑ j, c i j * v j :=
      add_le_add le_rfl (off_diagonal hc hs hv x)
    _ ≤ _ := by
      rw [← sum_add_distrib, upper]
      refine sum_le_sum fun i _ => ?_
      have hi := hv i
      have hx2 : (x i)^2 ≤ 1 := by nlinarith [(hx i).1, (hx i).2]
      calc
        _ = (x i)^2 * (act c d v i / v i) := by unfold act; field_simp; ring
        _ ≤ 1 * max 0 (act c d v i / v i) :=
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg (x i))).trans
            (mul_le_mul_of_nonneg_right hx2 (le_max_left _ _))
        _ = _ := one_mul _


def step (c : ι → ι → ℝ) (d A v : ι → ℝ) (i : ι) :=
  min 1 (v i + act c d v i / A i)

def iter (c : ι → ι → ℝ) (d A : ι → ℝ) : ℕ → ι → ℝ
  | 0 => fun _ => 1
  | n+1 => step c d A (iter c d A n)

theorem step_eq (c : ι → ι → ℝ) (d : ι → ℝ) (ha : Pos A) (v : ι → ℝ) (i : ι) :
    step c d A v i = min 1 (((A i + d i) * v i + ∑ j, c i j * v j) / A i) := by
  have hi := ha i
  unfold step act
  congr 1
  field_simp
  ring

theorem step_mono (hc : ∀ i j, 0 ≤ c i j) (ha : Pos A) (hd : ∀ i, 0 < A i + d i)
    (h : x ≤ v) : step c d A x ≤ step c d A v := by
  intro i
  rw [step_eq c d ha, step_eq c d ha]
  exact min_le_min le_rfl (div_le_div_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left (h i) (hd i).le)
      (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hc i j))) (ha i).le)

theorem iter_bounds (hc : ∀ i j, 0 ≤ c i j) (ha : Pos A) (hd : ∀ i, 0 < A i + d i)
    (n : ℕ) : Pos (iter c d A n) ∧ Box (iter c d A n) ∧ iter c d A (n+1) ≤ iter c d A n := by
  induction n with
  | zero =>
    exact ⟨fun _ => zero_lt_one, fun _ => ⟨zero_le_one, le_rfl⟩, fun _ => min_le_left _ _⟩
  | succ n ih =>
    have hp : Pos (step c d A (iter c d A n)) := by
      intro i
      rw [step_eq c d ha]
      exact lt_min zero_lt_one (div_pos (add_pos_of_pos_of_nonneg
        (mul_pos (hd i) (ih.1 i))
        (sum_nonneg fun j _ => mul_nonneg (hc i j) (ih.1 j).le)) (ha i))
    exact ⟨hp, fun i => ⟨(hp i).le, min_le_left _ _⟩, step_mono hc ha hd ih.2.2⟩

theorem scalar_gap {t a w : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (ha : 0 < a)
    (h : min 1 (t + w/a) ≤ t) :
    max 0 (w/t) - t*w ≤ a*(t - min 1 (t+w/a)) := by
  by_cases hw : 0 < w
  · have he : t = 1 := ht1.eq_of_not_lt fun hlt =>
      (not_lt_of_ge h) (lt_min hlt (lt_add_of_pos_right _ (div_pos hw ha)))
    rw [max_eq_right (div_pos hw ht).le, he, div_one, one_mul, sub_self]
    exact mul_nonneg ha.le (sub_nonneg.mpr (he ▸ h))
  · have hw' := le_of_not_gt hw
    rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg hw' ht.le),
      min_eq_right ((add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hw' ha.le)).trans ht1)]
    have e : a * (t - (t+w/a)) = -w := by field_simp; ring
    rw [e]
    nlinarith


def mass (A v : ι → ℝ) := ∑ i, A i * v i

theorem step_gap (ha : Pos A) (hv : Pos v) (hb : Box v) (h : step c d A v ≤ v) :
    upper c d v - lower c d v ≤ mass A v - mass A (step c d A v) := by
  unfold upper lower mass
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sub]
  exact scalar_gap (hv i) (hb i).2 (ha i) (h i)

theorem total_gap (hc : ∀ i j, 0 ≤ c i j) (ha : Pos A) (hd : ∀ i, 0 < A i + d i)
    (T : ℕ) :
    (∑ j ∈ range T, (upper c d (iter c d A j) - lower c d (iter c d A j))) ≤ ∑ i, A i := by
  calc
    _ ≤ ∑ j ∈ range T, (mass A (iter c d A j) - mass A (iter c d A (j+1))) := by
      refine sum_le_sum fun j _ => ?_
      obtain ⟨hp, hb, hm⟩ := iter_bounds hc ha hd j
      exact step_gap ha hp hb hm
    _ = mass A (iter c d A 0) - mass A (iter c d A T) :=
      sum_range_sub' (fun j => mass A (iter c d A j)) T
    _ ≤ mass A (iter c d A 0) := sub_le_self _ (sum_nonneg fun i _ =>
      mul_nonneg (ha i).le ((iter_bounds hc ha hd T).1 i).le)
    _ = _ := by simp [mass, iter]

/-- A single common index already attains the stated bound. -/
theorem finite_gap (hc : ∀ i j, 0 ≤ c i j) (ha : Pos A) (hd : ∀ i, 0 < A i + d i)
    {T : ℕ} (hT : 0 < T) :
    ∃ j < T, upper c d (iter c d A j) - lower c d (iter c d A j) ≤ (∑ i, A i) / T := by
  have ht : (0 : ℝ) < T := by exact_mod_cast hT
  by_contra! h
  have hlt : (∑ _j ∈ range T, (∑ i, A i) / (T : ℝ)) <
      ∑ j ∈ range T, (upper c d (iter c d A j) - lower c d (iter c d A j)) :=
    sum_lt_sum_of_nonempty ⟨0, mem_range.mpr hT⟩ fun j hj => h j (mem_range.mp hj)
  have hh := hlt.trans_le (total_gap hc ha hd T)
  rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ ht.ne'] at hh
  exact lt_irrefl _ hh

theorem arbitrary_accuracy (hc : ∀ i j, 0 ≤ c i j) (d : ι → ℝ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ v, Pos v ∧ Box v ∧ upper c d v - lower c d v < ε := by
  let a : ι → ℝ := fun i => |d i| + 1
  have ha : Pos a := by intro i; dsimp [a]; positivity
  have hd : ∀ i, 0 < a i + d i := by
    intro i
    dsimp [a]
    linarith [neg_le_abs (d i)]
  obtain ⟨T, hT⟩ := exists_nat_gt ((∑ i, a i) / ε)
  have ht := lt_of_le_of_lt (div_nonneg (sum_nonneg fun i _ => (ha i).le) he.le) hT
  obtain ⟨j, _, hj⟩ := finite_gap hc ha hd (show 0 < T by exact_mod_cast ht)
  obtain ⟨hp, hb, _⟩ := iter_bounds hc ha hd j
  exact ⟨_, hp, hb, hj.trans_lt ((div_lt_iff₀ ht).2
    (by rw [mul_comm]; exact (div_lt_iff₀ he).1 hT))⟩

/-- The exact finite dual identity, with no invertibility or irreducibility condition. -/
theorem finite_duality (hc : ∀ i j, 0 ≤ c i j) (hs : ∀ i j, c i j = c j i)
    (d : ι → ℝ) :
    sSup (lower c d '' {x | Box x}) = sInf (upper c d '' {v | Pos v}) := by
  have hb : Box (fun _ : ι => 1) := fun _ => ⟨zero_le_one, le_rfl⟩
  have hp : Pos (fun _ : ι => 1) := fun _ => zero_lt_one
  have hL : (lower c d '' {x | Box x}).Nonempty := ⟨_, _, hb, rfl⟩
  have hU : (upper c d '' {v | Pos v}).Nonempty := ⟨_, _, hp, rfl⟩
  have bl : BddAbove (lower c d '' {x | Box x}) := by
    refine ⟨upper c d (fun _ => 1), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact weak_duality hc hs hx hp d
  have bu : BddBelow (upper c d '' {v | Pos v}) := by
    refine ⟨lower c d (fun _ => 1), ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact weak_duality hc hs hb hv d
  apply le_antisymm
  · refine csSup_le hL ?_
    rintro _ ⟨x, hx, rfl⟩
    refine le_csInf hU ?_
    rintro _ ⟨v, hv, rfl⟩
    exact weak_duality hc hs hx hv d
  · by_contra! h
    obtain ⟨v, hv, hx, hgap⟩ := arbitrary_accuracy hc d (sub_pos.mpr h)
    exact (not_lt_of_ge (sub_le_sub (csInf_le bu ⟨v, hv, rfl⟩)
      (le_csSup bl ⟨v, hx, rfl⟩))) hgap

theorem max_exists (c : ι → ι → ℝ) (d : ι → ℝ) :
    ∃ x, Box x ∧ lower c d x = sSup (lower c d '' {x | Box x}) := by
  have hcont : Continuous (lower c d) := by
    unfold lower act
    exact continuous_finset_sum _ fun i _ => (continuous_apply i).mul
      ((continuous_const.mul (continuous_apply i)).add
        (continuous_finset_sum _ fun j _ => continuous_const.mul (continuous_apply j)))
  have heq : {x : ι → ℝ | Box x} = Set.Icc (0 : ι → ℝ) 1 := by
    ext x
    exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩,
      fun h i => ⟨h.1 i, h.2 i⟩⟩
  have hcom : IsCompact {x : ι → ℝ | Box x} := heq.symm ▸ isCompact_Icc
  obtain ⟨x, hx, hmax⟩ := hcom.exists_isMaxOn
    ⟨fun _ => 1, fun _ => ⟨zero_le_one, le_rfl⟩⟩ hcont.continuousOn
  refine ⟨x, hx, Eq.symm (IsGreatest.csSup_eq ?_)⟩
  refine ⟨⟨x, hx, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact hmax hy

/-! Reversible-chain form. The measure need not be normalised. -/
def flow (μ : ι → ℝ) (r : ι → ι → ℝ) (i j : ι) := μ i * r i j
def diag (μ : ι → ℝ) (r : ι → ι → ℝ) (b : ι → ℝ) (i : ι) :=
  μ i * (b i - ∑ j, r i j)
def residual (r : ι → ι → ℝ) (b v : ι → ℝ) (i : ι) :=
  b i * v i + ∑ j, r i j * (v j - v i)
def test (μ : ι → ℝ) (r : ι → ι → ℝ) (b x : ι → ℝ) :=
  (∑ i, μ i * (b i * (x i)^2)) - (∑ i, ∑ j, μ i * r i j * (x i - x j)^2) / 2
def cert (μ : ι → ℝ) (r : ι → ι → ℝ) (b v : ι → ℝ) :=
  ∑ i, μ i * max 0 (residual r b v i / v i)

variable {μ b : ι → ℝ} {r : ι → ι → ℝ}

theorem weighted_act (μ : ι → ℝ) (r : ι → ι → ℝ) (b v : ι → ℝ) (i : ι) :
    act (flow μ r) (diag μ r b) v i = μ i * residual r b v i := by
  unfold act flow diag residual
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, mul_assoc, ← mul_sum]
  ring

theorem test_eq (hs : ∀ i j, μ i * r i j = μ j * r j i) (b x : ι → ℝ) :
    test μ r b x = lower (flow μ r) (diag μ r b) x := by
  let z (i j : ι) := μ i * r i j * (x i * (x i - x j))
  have e : (∑ i, ∑ j, μ i * r i j * (x i - x j)^2) =
      (∑ i, ∑ j, z i j) + (∑ i, ∑ j, z i j) := by
    conv_rhs => rhs; rw [sum_comm]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    dsimp [z]
    rw [hs j i]
    ring
  unfold test lower
  rw [e, add_self_div_two, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [weighted_act]
  unfold residual
  simp only [mul_add, mul_sum]
  have hz : (∑ j, z i j) = -(∑ j, x i * (μ i * (r i j * (x j - x i)))) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun j _ => by dsimp [z]; ring
  rw [hz]
  ring

theorem cert_eq (hμ : Pos μ) (r : ι → ι → ℝ) (b v : ι → ℝ) :
    cert μ r b v = upper (flow μ r) (diag μ r b) v := by
  refine sum_congr rfl fun i _ => ?_
  rw [weighted_act, mul_div_assoc, mul_max_of_nonneg _ _ (hμ i).le, mul_zero]

/-- Finite part of Theorem 20.1. The maximum is attained on the primal side. -/
theorem reversible_duality (hμ : Pos μ) (hr : ∀ i j, 0 ≤ r i j)
    (hs : ∀ i j, μ i * r i j = μ j * r j i) (b : ι → ℝ) :
    IsGreatest (test μ r b '' {x | Box x}) (sInf (cert μ r b '' {v | Pos v})) := by
  have hc : ∀ i j, 0 ≤ flow μ r i j := fun i j => mul_nonneg (hμ i).le (hr i j)
  obtain ⟨x, hx, hmax⟩ := max_exists (flow μ r) (diag μ r b)
  rw [show test μ r b = _ from funext (test_eq hs b),
      show cert μ r b = _ from funext (cert_eq hμ r b),
      ← finite_duality hc hs (diag μ r b), ← hmax]
  refine ⟨⟨x, hx, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  rw [hmax]
  refine le_csSup ⟨upper (flow μ r) (diag μ r b) (fun _ => 1), ?_⟩ ⟨y, hy, rfl⟩
  rintro _ ⟨z, hz, rfl⟩
  exact weak_duality hc hs hz (fun _ => zero_lt_one) _

def chainIter (r : ι → ι → ℝ) (b A : ι → ℝ) : ℕ → ι → ℝ
  | 0 => fun _ => 1
  | n+1 => fun i => min 1 (chainIter r b A n i + residual r b (chainIter r b A n) i / A i)

theorem chainIter_eq (hμ : Pos μ) (r : ι → ι → ℝ) (b A : ι → ℝ) (n : ℕ) :
    chainIter r b A n = iter (flow μ r) (diag μ r b) (fun i => μ i * A i) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext i
    rw [chainIter, ih, iter, step, weighted_act, mul_div_mul_left _ _ (hμ i).ne']

/-- Proposition 20.3 with the original rates, denominator and measure. -/
theorem reversible_gap (hμ : Pos μ) (hr : ∀ i j, 0 ≤ r i j)
    (hs : ∀ i j, μ i * r i j = μ j * r j i)
    (ha : Pos A) (hd : ∀ i, (∑ j, r i j) - b i < A i) {T : ℕ} (ht : 0 < T) :
    ∃ j < T, Pos (chainIter r b A j) ∧ Box (chainIter r b A j) ∧
      cert μ r b (chainIter r b A j) - test μ r b (chainIter r b A j) ≤
        (∑ i, μ i * A i) / T := by
  have hc : ∀ i j, 0 ≤ flow μ r i j := fun i j => mul_nonneg (hμ i).le (hr i j)
  have hw : Pos (fun i => μ i * A i) := fun i => mul_pos (hμ i) (ha i)
  have hd' : ∀ i, 0 < μ i * A i + diag μ r b i := by
    intro i
    unfold diag
    rw [← mul_add]
    exact mul_pos (hμ i) (by linarith [hd i])
  obtain ⟨j, hj, hgap⟩ := finite_gap hc hw hd' ht
  obtain ⟨hp, hb, _⟩ := iter_bounds hc hw hd' j
  refine ⟨j, hj, ?_⟩
  rw [chainIter_eq hμ, cert_eq hμ, test_eq hs]
  exact ⟨hp, hb, hgap⟩

end
end DirichletBox
