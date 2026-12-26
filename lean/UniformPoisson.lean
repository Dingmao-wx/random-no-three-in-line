import CriticalPoisson

/-! Uniform Poisson approximation on all regions of bounded mean. -/
namespace Conditioning.Square
open Finset Real Filter Topology RandomGrid RandomGrid.Scan Conditioning.Factorial
noncomputable section
open scoped Classical

theorem tv_compare {f g h : ℕ → ℝ} (hf : Summable f) (hg : Summable g) (hh : Summable h) :
    tv f g ≤ tv f h + tv g h := by
  unfold tv
  rw [← add_div,← Summable.tsum_add (hf.sub hh).abs (hg.sub hh).abs]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine ((hf.sub hg).abs).tsum_le_tsum ?_ ((hf.sub hh).abs.add (hg.sub hh).abs)
  intro i
  simpa only [Pi.sub_apply,abs_sub_comm (h i) (g i)] using abs_sub_le (f i) (h i) (g i)

theorem poisson_tv_cont {μ : ℕ → ℝ} {a : ℝ} (hp : ∀ i, 0 ≤ μ i)
    (ht : Tendsto μ atTop (𝓝 a)) :
    Tendsto (fun i => tv (poissonMass (μ i)) (poissonMass a)) atTop (𝓝 0) := by
  apply discrete_tv _ (poisson_total a)
  · intro k
    exact ht.neg.rexp.mul ((ht.pow k).div_const _)
  · refine Eventually.of_forall fun i => ⟨poisson_total _,fun k => ?_⟩
    have := hp i
    unfold poissonMass
    positivity

variable {c C a ε B : ℝ} {N : ℕ → ℕ}

theorem subseq_poisson_tv (hn : Tendsto N atTop atTop) (hc : 0 < c)
    (d : ℕ → ℝ) (hd : ∀ i, d i ∈ Set.Icc c C) (R : ∀ i, Finset (Point (N i)))
    (hm : Tendsto (fun i => regionMean (R i) (d i/N i)) atTop (𝓝 a)) :
    Tendsto (fun i => tv (regionMass (R i) (d i/N i)) (poissonMass a)) atTop (𝓝 0) := by
  have hu : Tendsto (fun i => C/(N i:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
  have hh : ∀ᶠ i in atTop, 0 < N i ∧ d i/N i ≤ 1/2 := by
    filter_upwards [hn.eventually (eventually_gt_atTop 0),
      hu.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num)] with i hi hci
    exact ⟨hi,(div_le_div_of_nonneg_right (hd i).2 (by positivity)).trans hci.le⟩
  refine factorial_poisson_tv (fun i => (univ : Finset (Point (N i))).powerset)
    (fun i => bernWeight univ (d i/N i)) (fun i s => (R i ∩ iso (triples (N i)) s).card)
    ?_ (Eventually.of_forall fun _ => bern_total _) ?_
  · filter_upwards [hh] with i hi s _
    have hp := hc.trans_le (hd i).1
    have hq : 0 ≤ 1-d i/N i := by linarith [hi.2]
    unfold bernWeight
    positivity
  · exact regional_moments_along hn hc (Eventually.of_forall hd) R hm

/-- One grid-size threshold works simultaneously for all admissible
parameters and all deterministic regions with bounded expectation. -/
theorem uniform_regional_poisson (hc : 0 < c) (C B : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ d ∈ Set.Icc c C, ∀ R : Finset (Point n),
      regionMean R (d/n) ≤ B →
      tv (regionMass R (d/n)) (poissonMass (regionMean R (d/n))) < ε := by
  have hu : Tendsto (fun n : ℕ => C/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨n₀,h₀⟩ := eventually_atTop.1 (hu.eventually_lt_const zero_lt_one)
  by_contra bad
  rw [not_eventually,frequently_atTop] at bad
  push_neg at bad
  choose M hM d hd R hB hv using fun i => bad (max i n₀)
  have ht : Tendsto M atTop atTop :=
    tendsto_atTop_mono (fun i => (le_max_left i n₀).trans (hM i)) tendsto_id
  let μ := fun i => regionMean (R i) (d i/M i)
  have hp (i : ℕ) : 0 ≤ μ i := by
    have hd' := hc.trans_le (hd i).1
    have hq := sub_nonneg.mpr ((div_le_div_of_nonneg_right (hd i).2 (by positivity)).trans
      (h₀ (M i) ((le_max_right i n₀).trans (hM i))).le)
    unfold μ regionMean
    apply sum_nonneg
    intro s _
    unfold bernWeight
    positivity
  have hm (i : ℕ) : μ i ∈ Set.Icc 0 B := ⟨hp i,hB i⟩
  obtain ⟨a,_,φ,hφ,ha⟩ := isCompact_Icc.tendsto_subseq hm
  have h₁ := subseq_poisson_tv (ht.comp hφ.tendsto_atTop) hc (d ∘ φ)
    (fun i => hd (φ i)) (fun i => R (φ i)) ha
  have h₂ := poisson_tv_cont (fun i => hp (φ i)) ha
  have h := h₁.add h₂
  rw [zero_add] at h
  obtain ⟨i,hi⟩ := (h.eventually_lt_const he).exists
  have hs : Summable (regionMass (R (φ i)) (d (φ i)/M (φ i))) :=
    (mass_total (univ : Finset (Point (M (φ i)))).powerset
      (bernWeight univ (d (φ i)/M (φ i)))
      (fun s => (R (φ i) ∩ iso (triples (M (φ i))) s).card)).summable
  exact (not_lt.mpr (hv (φ i))) ((tv_compare hs (poisson_total (μ (φ i))).summable
    (poisson_total a).summable).trans_lt hi)

end
end Conditioning.Square
