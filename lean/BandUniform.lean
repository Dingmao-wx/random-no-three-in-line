import BoundaryBand

/-! Uniform convergence on compact parameter ranges and a criterion for the full mean. -/
namespace Conditioning.Square
open Finset Real Filter Topology RandomGrid
noncomputable section

variable {a b T ε : ℝ} {K : Set ℝ}

theorem compact_eventually (hK : IsCompact K) {P : ℕ → ℝ → Prop}
    (h : ∀ (N : ℕ → ℕ) (c : ℕ → ℝ) (c₀ : ℝ), (∀ i, 0 < N i) →
      Tendsto N atTop atTop → c₀ ∈ K → Tendsto c atTop (𝓝 c₀) →
      ∀ᶠ i in atTop, P (N i) (c i)) :
    ∀ᶠ n in atTop, ∀ d ∈ K, P n d := by
  by_contra bad
  rw [not_eventually,frequently_atTop] at bad
  push_neg at bad
  choose M hm x hx he using fun i => bad (i+1)
  have hpos (i : ℕ) : 0 < M i := Nat.zero_lt_of_lt (hm i)
  have ht : Tendsto M atTop atTop := tendsto_atTop_mono
    (fun i => (Nat.le_succ i).trans (hm i)) tendsto_id
  obtain ⟨d,hd,φ,hφ,hx'⟩ := hK.tendsto_subseq hx
  obtain ⟨i,hi⟩ := (h (M ∘ φ) (x ∘ φ) d (fun i => hpos (φ i))
    (ht.comp hφ.tendsto_atTop) hd hx').exists
  exact he (φ i) hi

theorem edgeK_tendsto {c : ℕ → ℝ} {d : ℝ} (hd : 0 < d) (hc : Tendsto c atTop (𝓝 d)) :
    Tendsto (fun i => edgeK (c i)) atTop (𝓝 (edgeK d)) :=
  (edgeK_continuous.continuousAt (isOpen_Ioi.mem_nhds hd)).tendsto.comp hc

def bandRatio (n : ℕ) (d T : ℝ) :=
  regionMean (boundaryBand n T) (d/n) / meanScale n d / edgeK d

def expTail (d T : ℝ) := Real.exp (-(6/π^2)*d^2*T)

theorem uniform_band (hK : IsCompact K) (hpos : K ⊆ Set.Ioi 0) (hT : 0 ≤ T) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ d ∈ K, |bandRatio n d T - (1 - expTail d T)| < ε := by
  apply compact_eventually hK
  intro N c d hN ht hd hc
  have hp : 0 < d := hpos hd
  have h := (band_mean_limit hN ht hc hp hT).div (edgeK_tendsto hp hc) (edgeK_pos hp).ne'
  rw [mul_div_cancel_left₀ _ (edgeK_pos hp).ne'] at h
  have he : Tendsto (fun i => expTail (c i) T) atTop (𝓝 (expTail d T)) :=
    Real.continuous_exp.continuousAt.tendsto.comp
      (((hc.pow 2).const_mul (-(6/π^2))).mul_const T)
  have hu := (h.sub (he.const_sub 1)).abs
  rw [expTail,sub_self,abs_zero] at hu
  exact hu.eventually_lt_const hε

theorem uniform_whole_lower (hK : IsCompact K) (hpos : K ⊆ Set.Ioi 0) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ d ∈ K, 1 - ε < wholeRatio n d / edgeK d := by
  apply compact_eventually hK
  intro N c d hN ht hd hc
  have hp : 0 < d := hpos hd
  have hl : (1-ε)*edgeK d < edgeK d := by nlinarith [mul_pos hε (edgeK_pos hp)]
  obtain ⟨r,hr,hr'⟩ := exists_between hl
  filter_upwards [whole_lower hN ht hc hp hr',
    ((edgeK_tendsto hp hc).const_mul (1-ε)).eventually_lt_const hr,
    hc.eventually_const_lt hp] with i hi hi' hci
  exact (lt_div_iff₀ (edgeK_pos hci)).mpr (hi'.trans hi)

def tailRatio (n : ℕ) (d T : ℝ) :=
  regionMean (boundaryBand n T)ᶜ (d/n) / meanScale n d / edgeK d

theorem whole_split (n : ℕ) (d T : ℝ) :
    wholeRatio n d / edgeK d = bandRatio n d T + tailRatio n d T := by
  unfold wholeRatio bandRatio tailRatio
  rw [region_mean,region_mean,region_mean,← add_div,← add_div,
    sum_add_sum_compl]

theorem expTail_small (ha : 0 < a) (hε : 0 < ε) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ d ≥ a, expTail d T < ε := by
  have hn : -(6/π^2)*a^2 < 0 := by
    have := Real.pi_pos
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)
  have h := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hn)
  obtain ⟨T,hT,hu⟩ := ((eventually_ge_atTop (0:ℝ)).and (h.eventually_lt_const hε)).exists
  refine ⟨T,hT,fun d hd => lt_of_le_of_lt (Real.exp_le_exp.mpr ?_) hu⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_left
    (pow_le_pow_left₀ ha.le hd 2) (neg_nonpos.mpr (by positivity))) hT

/-- The full Bernoulli asymptotic is equivalent to a single upper estimate outside fixed bands.
The depth cutoff may depend on the error tolerance but must work on the entire parameter range. -/
theorem mean_iff_tail (ha : 0 < a) (b : ℝ) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ d ∈ Set.Icc a b,
      |wholeRatio n d / edgeK d - 1| < ε) ↔
    (∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 ≤ T ∧ ∀ᶠ n : ℕ in atTop, ∀ d ∈ Set.Icc a b,
      tailRatio n d T < ε) := by
  have hp : Set.Icc a b ⊆ Set.Ioi 0 := fun _ hd => ha.trans_le hd.1
  constructor
  · intro h ε hε
    have hδ : 0 < ε/3 := by positivity
    obtain ⟨T,hT,he⟩ := expTail_small ha hδ
    refine ⟨T,hT,?_⟩
    filter_upwards [h _ hδ,uniform_band isCompact_Icc hp hT hδ] with n hn hb d hd
    linarith [(abs_lt.mp (hn d hd)).2,(abs_lt.mp (hb d hd)).1,whole_split n d T,he d hd.1]
  · intro h ε hε
    have hδ : 0 < ε/2 := by positivity
    obtain ⟨T,hT,he⟩ := h _ hδ
    filter_upwards [uniform_whole_lower isCompact_Icc hp hε,he,
      uniform_band isCompact_Icc hp hT hδ] with n hl hn hb d hd
    rw [abs_lt]
    have hpos : 0 < expTail d T := Real.exp_pos _
    constructor
    · linarith [hl d hd]
    · linarith [hn d hd,(abs_lt.mp (hb d hd)).2,whole_split n d T]

end
end Conditioning.Square
