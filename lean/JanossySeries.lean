import FieldInsertion
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Summing the layers of an independent random finite set. -/
namespace Conditioning.Pattern
open Finset Factorial Filter Topology
noncomputable section

variable {α M : Type*} [DecidableEq α] [Fintype α] [AddCommMonoid M]
  {q : α → ℝ} {f : M → ℝ}

theorem janossy_start (q : α → ℝ) (m : α → M) (f : M → ℝ) :
    janossy q m f 0 = fieldWeight q ∅ * f 0 := by
  simp [janossy,evaluate,sectionTest,mul_ite]

theorem janossy_majorant (hq : ∀ x, q x ∈ Set.Icc (0:ℝ) 1) (m : α → M)
    (hf : ∀ a, |f a| ≤ 1) (k : ℕ) :
    |janossy q m f k| ≤ (∑ x, q x)^k / k.factorial := by
  have he : janossy q m f k = ∑ S ∈ (univ : Finset α).powersetCard k,
      fieldWeight q S * f (∑ x ∈ S, m x) := by
    rw [powersetCard_eq_filter,sum_filter]
    simp only [janossy,evaluate,id_eq,sectionTest,mul_ite,mul_zero]
  rw [he]
  have hl := distinct_le univ (fun x => (hq x).1) k
  unfold distinct at hl
  rw [mul_comm] at hl
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ ((le_div_iff₀ (by positivity)).mpr hl))
  refine sum_le_sum fun S _ => ?_
  rw [abs_mul,abs_of_nonneg (field_nn hq S)]
  refine (mul_le_of_le_one_right (field_nn hq S) (hf _)).trans ?_
  refine mul_le_of_le_one_right (weight_nn (fun x => (hq x).1) S) ?_
  exact prod_le_one (fun x _ => sub_nonneg.mpr (hq x).2)
    (fun x _ => sub_le_self _ (hq x).1)

theorem janossy_total (q : α → ℝ) (m : α → M) (f : M → ℝ) :
    HasSum (janossy q m f)
      (evaluate (fieldWeight q) id (fun S => f (∑ x ∈ S, m x))) := by
  have h := hasSum_sum (s := (univ : Finset α).powerset)
    (fun S _ => hasSum_ite_eq S.card (fieldWeight q S * f (∑ x ∈ S, m x)))
  apply h.congr_fun
  intro k
  simp only [janossy,evaluate,id_eq,sectionTest,mul_ite,mul_zero,eq_comm]

variable {β : ℕ → Type*} [∀ n, DecidableEq (β n)] [∀ n, Fintype (β n)]
  {p : ∀ n, β n → ℝ} {m : ∀ n, β n → M} {μ : ℝ}

theorem janossy_sum_limit (hp : ∀ᶠ n in atTop, ∀ x, p n x ∈ Set.Icc (0:ℝ) 1)
    (hm : Tendsto (fun n => ∑ x, p n x) atTop (𝓝 μ))
    (hf : ∀ a, |f a| ≤ 1) {J : ℕ → ℝ}
    (h : ∀ k, Tendsto (fun n => janossy (p n) (m n) f k) atTop (𝓝 (J k))) :
    Summable J ∧ Tendsto (fun n => evaluate (fieldWeight (p n)) id
      (fun S => f (∑ x ∈ S, m n x))) atTop (𝓝 (∑' k, J k)) := by
  have ha : ∀ᶠ n in atTop, ∀ k, ‖janossy (p n) (m n) f k‖ ≤ (μ+1)^k / k.factorial := by
    filter_upwards [hp,hm.eventually_lt_const (by linarith : μ < μ+1)] with n hn hi k
    rw [Real.norm_eq_abs]
    exact (janossy_majorant hn (m n) hf k).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀
        (sum_nonneg fun x _ => (hn x).1) hi.le k) (Nat.cast_nonneg _))
  have hs := Real.summable_pow_div_factorial (μ+1)
  refine ⟨Summable.of_norm_bounded _ hs (fun k =>
    le_of_tendsto ((h k).norm) (ha.mono fun _ hn => hn k)),?_⟩
  exact (tendsto_tsum_of_dominated_convergence hs h ha).congr'
    (Eventually.of_forall fun n => (janossy_total (p n) (m n) f).tsum_eq)

end
end Conditioning.Pattern
