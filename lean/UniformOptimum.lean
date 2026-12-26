import EventualGrid
import ChooseBudget

/-! Uniform conditional product Poisson convergence at the exact sample size. -/
namespace Conditioning.Bridges
open Filter Topology
open Finset Real Decouple Stein Slices Square RandomGrid
noncomputable section
open scoped Classical
variable {n K m : ℕ} {p : ℝ}
variable {c C d a b : ℝ} {U : Regions n} {R : Finset (Point n)}
variable {f : ℕ → List ℕ → ℝ}
variable {s S k B : ℕ} {δ A : ℝ}
variable {Y X : ℝ}

theorem uniform_optimum (hc : 0 < c) (C : ℝ) (S : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ d ∈ Set.Icc c C, ∀ U : Regions n, U.Pairwise Disjoint →
      U.length ≤ S → fixedTV d U < ε := by
  by_cases hC : 0 < C
  case neg =>
    exact Eventually.of_forall fun _ _ hd => False.elim (hC ((hc.trans_le hd.1).trans_le hd.2))
  obtain ⟨k,hk⟩ := choose_depth hc
  obtain ⟨δ,hδ,h1,hs,hd⟩ := choose_tolerance S k he
  obtain ⟨K,X,Y,h⟩ := choose_budget hc C hδ h1 hδ h1
  have ht := ((stein_rate_zero hc C).abs.const_mul (S:ℝ)).const_add (4098*δ)
  rw [abs_zero,mul_zero,add_zero] at ht
  filter_upwards [eventual_global hc hC K hk hδ h.x,ht.eventually_lt_const hs]
    with n hg hn d hd' U hu hl
  exact (global_optimum hc hd'.1 hd'.2 h (hg d hd') hu hl).trans_lt (max_lt hn hd)

theorem slow_growth (hc : 0 < c) (C : ℝ) :
    ∃ s : ℕ → ℕ, Monotone s ∧ Tendsto s atTop atTop ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ d ∈ Set.Icc c C,
        ∀ U : Regions n, U.Pairwise Disjoint → U.length ≤ s n → fixedTV d U < ε := by
  have h (i : ℕ) := eventually_atTop.mp
    (uniform_optimum hc C i (by positivity : (0:ℝ) < 1/((i:ℝ)+1)))
  choose T hT using h
  let P := fun n i : ℕ => i = 0 ∨ T i ≤ n
  let s := fun n : ℕ => Nat.findGreatest (P n) n
  have hs (n : ℕ) : P n (s n) :=
    Nat.findGreatest_spec (Nat.zero_le n) (show P n 0 from Or.inl rfl)
  have hm : Monotone s := by
    intro m n hmn
    refine Nat.le_findGreatest ((Nat.findGreatest_le m).trans hmn) ?_
    exact (hs m).imp_right (fun h => h.trans hmn)
  have ht : Tendsto s atTop atTop := by
    refine tendsto_atTop.2 (fun i => ?_)
    filter_upwards [eventually_ge_atTop i,eventually_ge_atTop (T i)] with n hn hi
    exact Nat.le_findGreatest hn (show P n i from Or.inr hi)
  refine ⟨s,hm,ht,?_⟩
  intro ε he
  have hv := tendsto_one_div_add_atTop_nhds_zero_nat.comp ht
  filter_upwards [hv.eventually_lt_const he,ht.eventually_ge_atTop 1] with n hn hi d hd U hu hl
  have htn : T (s n) ≤ n := (hs n).resolve_left (by omega)
  exact (hT (s n) n htn d hd U hu hl).trans hn

end
end Conditioning.Bridges
