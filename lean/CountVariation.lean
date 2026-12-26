import PoissonSieve
import Mathlib.Analysis.Normed.Group.Tannery

/-! Pointwise convergence of discrete laws upgrades to total variation. -/
namespace Conditioning.Factorial
open Finset Real Filter Topology
noncomputable section

def tv (f g : ℕ → ℝ) := (∑' i, |f i - g i|) / 2

theorem mass_total {α : Type*} (S : Finset α) (w : α → ℝ) (X : α → ℕ) :
    HasSum (mass S w X) (∑ s ∈ S, w s) := by
  have h := hasSum_sum (s := S) (fun s _ => hasSum_ite_eq (X s) (w s))
  apply h.congr_fun
  intro k
  simp only [mass,sum_filter,eq_comm]

theorem overlap_tv {f g : ℕ → ℝ} (hf : HasSum f 1) (hg : HasSum g 1)
    (h : Summable (fun i => min (f i) (g i))) :
    tv f g = 1 - ∑' i, min (f i) (g i) := by
  have he : HasSum (fun i => |f i - g i|) (1+1-2*∑' i, min (f i) (g i)) := by
    apply ((hf.add hg).sub (h.hasSum.mul_left 2)).congr_fun
    intro i
    rcases le_total (f i) (g i) with hl|hl
    · rw [min_eq_left hl,abs_of_nonpos (sub_nonpos.mpr hl)]
      ring
    · rw [min_eq_right hl,abs_of_nonneg (sub_nonneg.mpr hl)]
      ring
  rw [tv,he.tsum_eq]
  ring

theorem discrete_tv {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ}
    (hf : ∀ᶠ n in atTop, HasSum (f n) 1 ∧ ∀ i, 0 ≤ f n i)
    (hg : HasSum g 1) (h : ∀ i, Tendsto (fun n => f n i) atTop (𝓝 (g i))) :
    Tendsto (fun n => tv (f n) g) atTop (𝓝 0) := by
  have hp (i : ℕ) : 0 ≤ g i :=
    ge_of_tendsto (h i) (hf.mono fun _ hn => hn.2 i)
  have he : Tendsto (fun n => ∑' i, min (f n i) (g i)) atTop (𝓝 (∑' i, g i)) := by
    apply tendsto_tsum_of_dominated_convergence hg.summable
    · intro i
      simpa only [min_self] using (h i).min (tendsto_const_nhds (x := g i))
    · filter_upwards [hf] with n hn i
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min (hn.2 i) (hp i))]
      exact min_le_right ..
  rw [hg.tsum_eq] at he
  have ht := he.const_sub 1
  rw [sub_self] at ht
  apply ht.congr'
  filter_upwards [hf] with n hn
  exact (overlap_tv hn.1 hg (Summable.of_nonneg_of_le
    (fun i => le_min (hn.2 i) (hp i)) (fun i => min_le_right ..) hg.summable)).symm

theorem factorial_poisson {α : ℕ → Type*} (S : ∀ n, Finset (α n))
    (w : ∀ n, α n → ℝ) (X : ∀ n, α n → ℕ) {μ : ℝ}
    (hw : ∀ᶠ n in atTop, ∀ s ∈ S n, 0 ≤ w n s)
    (hm : ∀ j, Tendsto (fun n => moment (S n) (w n) (X n) j) atTop (𝓝 (μ^j)))
    (k : ℕ) : Tendsto (fun n => mass (S n) (w n) (X n) k) atTop (𝓝 (poissonMass μ k)) :=
  sieve_limit k (hw.mono fun n hn => weighted_sieve (S n) (w n) (X n) hn k) hm

theorem factorial_poisson_tv {α : ℕ → Type*} (S : ∀ n, Finset (α n))
    (w : ∀ n, α n → ℝ) (X : ∀ n, α n → ℕ) {μ : ℝ}
    (hw : ∀ᶠ n in atTop, ∀ s ∈ S n, 0 ≤ w n s)
    (ht : ∀ᶠ n in atTop, ∑ s ∈ S n, w n s = 1)
    (hm : ∀ j, Tendsto (fun n => moment (S n) (w n) (X n) j) atTop (𝓝 (μ^j))) :
    Tendsto (fun n => tv (mass (S n) (w n) (X n)) (poissonMass μ)) atTop (𝓝 0) := by
  refine discrete_tv ?_ (poisson_total μ) (factorial_poisson S w X hw hm)
  filter_upwards [hw,ht] with n hn he
  exact ⟨he ▸ mass_total (S n) (w n) (X n),fun _ =>
    sum_nonneg fun s hs => hn s (mem_filter.mp hs).1⟩

end
end Conditioning.Factorial
