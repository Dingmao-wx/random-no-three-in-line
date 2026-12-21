import RandomGrid.ScanTarget
import RandomGrid.Lemma4

/-! Sufficient moment and entropy bounds for the scan. This interface
keeps the construction separate from all asymptotic conversions. -/
namespace RandomGrid.Scan
open Directions Coupling Filter Topology Real
noncomputable section
variable {k : ℕ → ℕ} {w : ∀ n, Point n → ℝ} {p : ℕ → ℝ} {x : ℝ}

def MomentWitness (k : ℕ → ℕ) (w : ∀ n, Point n → ℝ) : Prop :=
  ∃ (A D : ℝ) (a : ℕ → ℝ), 0 ≤ A ∧ Tendsto a atTop (𝓝 1) ∧
    ∀ᶠ n in atTop, ∃ P : Law (grid n),
      (k n:ℝ) ≤ P.mean ∧ P.mean ≤ target n (k n) ∧
      P.deviation (target n (k n)) ≤ D*(k n:ℝ)^2/logN n^12 ∧
      P.mean*(log ((grid n).card:ℝ)-log (k n:ℝ)-A) -
        a n*target n (k n)^3*tripleWeight (w n) ≤ P.entropy

theorem layer_sparse (h : Regime p)
    (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 x)) :
    Tendsto (fun n => (k n:ℝ)/n) atTop (𝓝 0) := by
  have ht := hk.mul h.sparse.sqrt
  rw [sqrt_zero,mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [h.grows.eventually_gt_atTop 0,logN_top.eventually_gt_atTop 0]
    with n hd hl
  rw [scale,div_mul_eq_div_div,div_mul_cancel₀ _ (by positivity)]

theorem MomentWitness.entropy (hw : MomentWitness k w)
    (h : Regime p) (hx : 0 < x)
    (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 x)) : EntropyWitness k w := by
  obtain ⟨A,D,a,hA,ha,he⟩ := hw
  refine ⟨3*A,fun n => a n*inflation n^3,?_,?_⟩
  · simpa using ha.mul (inflation_limit.pow 3)
  filter_upwards [he,logN_top.eventually_gt_atTop 1,logN_top.eventually_gt_atTop D,
    (layer_sparse h hk).eventually_lt_const zero_lt_one,h.layer_pos hx hk,
    eventually_gt_atTop (0:ℕ)] with n hw' hl hD hn hp hn'
  obtain ⟨P,hm,hu,hv,hH⟩ := hw'
  have hL := zero_lt_one.trans hl
  have ht := target_upper n (k n) hl.le
  refine ⟨P,hu.trans ht.1,?_,?_⟩
  · refine (P.concentration (by exact_mod_cast hp) hL hv).2.trans ?_
    rw [div_le_div_iff₀ (by positivity) hL,one_mul]
    exact (mul_le_mul_of_nonneg_right hD.le hL.le).trans
      (by rw [← sq]; exact pow_le_pow_right₀ hl.le (by decide))
  · have hkn : (k n:ℝ) ≤ n := ((div_lt_one (by positivity : (0:ℝ)<n)).mp hn).le
    have hr : 0 ≤ log ((grid n).card:ℝ)-log (k n:ℝ) := by
      rw [grid_size]
      exact sub_nonneg.mpr (log_le_log hp (hkn.trans
        (le_self_pow₀ (by exact_mod_cast hn') (by decide))))
    rw [target,mul_pow] at hH
    linarith only [hH,mul_le_mul_of_nonneg_right hm hr,
      mul_le_mul_of_nonneg_right (hu.trans ht.2) hA]

theorem lower_of_moments (h : Regime p) (hx : 0 < x)
    (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 x))
    (hw : ∀ (w : ∀ n, Point n → ℝ) (C : ℝ), ScanWeights w C → MomentWitness k w) :
    ScanLower gamma p k x :=
  lower_of_cost h hx hk fun v C hv => ((hw v C hv).entropy h hx hk).count h hx hk

theorem counts_of_moments
    (hw : ∀ (k : ℕ → ℕ) (w : ∀ n, Point n → ℝ) (C : ℝ), ScanWeights w C →
      Tendsto (fun n => (k n:ℝ)/n) atTop (𝓝 0) →
      (∀ a : ℕ, Tendsto (fun n => (k n:ℝ)/logN n^a) atTop atTop) → MomentWitness k w) :
    CountInputs gamma := by
  apply count_of_lemma3
  intro p k x h hx hk
  exact lower_of_moments h hx hk (fun v C hv =>
    hw k v C hv (layer_sparse h hk) (layer_log_powers h hx hk))

end
end RandomGrid.Scan
