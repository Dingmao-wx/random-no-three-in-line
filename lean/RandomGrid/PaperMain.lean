import RandomGrid.Retirement
import RandomGrid.FullCount
import RandomGrid.SampleN
import RandomGrid.FixedComparison

/-! Public statements of Lemma 3, equation (12), Theorem 1 and the
planting comparison. No auxiliary counting or scan assumptions. -/
namespace RandomGrid.Paper
open Filter Topology Real MeasureTheory Coupling Directions Scan.Params
noncomputable section
variable {p : ℕ → ℝ} {b k : ℕ → ℕ} {s δ : ℝ}

theorem lemma3 (h : Regime p) (hs : 0 < s)
    (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 s)) :
    ScanLower gamma p k s :=
  Scan.lower_of_moments h hs hk fun w C hw =>
    retirement.witness k w C hw (Scan.layer_sparse h hk) (Scan.layer_log_powers h hs hk)

theorem equation12 (h : Regime p) (hs : 0 < s)
    (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 s)) :
    (∀ᶠ n in atTop, 0 < fullCount k n) ∧
    Tendsto (fun n => (freeLog n (k n) - log (fullCount k n))/speed p n)
      atTop (𝓝 (gamma*s^3)) ∧
    ExactRate (speed p) (layerMoment p k 1) (rate gamma s) ∧
    ∀ b, FixedSize p b → ExactRate (speed p) (fixedMean b k) (rate gamma s) := by
  obtain ⟨hp,ht⟩ := counts.full_grid_limit h hs hk
  exact ⟨hp,ht,counts.mean p k s h hs hk,fun _ hf => counts.fixed_mean hf h hs hk⟩

theorem subcritical (hs : 0 < s) (ht : s < threshold gamma) : gamma*s^2 < 1 := by
  obtain ⟨_,he⟩ := threshold_spec gamma_pos
  rw [← he]
  exact mul_lt_mul_of_pos_left (by nlinarith) gamma_pos

theorem supercritical (ht : threshold gamma < s) : 1 < gamma*s^2 := by
  obtain ⟨hp,he⟩ := threshold_spec gamma_pos
  rw [← he]
  exact mul_lt_mul_of_pos_left (by nlinarith) gamma_pos

theorem critical_or_above (ht : threshold gamma ≤ s) : 1 ≤ gamma*s^2 := by
  rcases ht.eq_or_lt with he|he
  · rw [← he,(threshold_spec gamma_pos).2]
  · exact (supercritical he).le

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {R : (n : ℕ) → Ω → Finset (Point n)}

theorem maximum (h : Regime p)
    (law : BernLaw μ p R ∨ ∃ b, FixedSize p b ∧ FixedLaw μ b R) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => (M (R n ω):ℝ)/scale p n) atTop (𝓝 (threshold gamma)) := by
  rcases law with hl|⟨b,hf,hl⟩
  · exact counts.ae_threshold gamma_pos h hl
  · exact counts.fixed_ae_threshold gamma_pos h hf hl

theorem sample_n (law : FixedLaw μ id R) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => (M (R n ω):ℝ) /
      (n * √(log (log n)/(2*log n)))) atTop (𝓝 (threshold gamma)) :=
  counts.sample_n gamma_pos law

theorem below (h : Regime p)
    (law : BernLaw μ p R ∨ ∃ b, FixedSize p b ∧ FixedLaw μ b R)
    (hs : 0 < s) (ht : s < threshold gamma)
    (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 s)) :
    (∀ᵐ ω ∂μ, (∀ᶠ n in atTop, 0 < Z (R n ω) (k n)) ∧
      Tendsto (fun n => log (Z (R n ω) (k n):ℝ)/speed p n) atTop (𝓝 (rate gamma s))) ∧
    ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      0 < Z (R n ω) (k n) ∧
      pairProb (layer (R n ω) (k n)) (fun r => δ*k n ≤ (r:ℝ)) ≤ exp (-(c*speed p n)) := by
  have hu := subcritical hs ht
  rcases law with hl|⟨b,hf,hl⟩
  · exact ⟨counts.ae_count gamma_pos.le h hl hs hu hk,
      fun _ hd => counts.ae_overlap gamma_pos.le h hl hs hu hk hd⟩
  · exact ⟨counts.fixed_ae_count gamma_pos.le h hf hl hs hu hk,
      fun _ hd => counts.fixed_ae_overlap gamma_pos.le h hf hl hs hu hk hd⟩

end

theorem tail (h : Regime p) (ht : threshold gamma ≤ s)
    (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 s)) :
    (∀ᶠ n in atTop, 0 < tailProb p k n) ∧
    Tendsto (fun n => log (tailProb p k n)/speed p n) atTop (𝓝 (rate gamma s)) :=
  counts.tail_log_limit gamma_pos.le h ((threshold_spec gamma_pos).1.trans_le ht)
    (critical_or_above ht) hk

theorem fixed_tail (h : Regime p) (hf : FixedSize p b) (ht : threshold gamma ≤ s)
    (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 s)) :
    (∀ᶠ n in atTop, 0 < fixedTail b k n) ∧
    Tendsto (fun n => log (fixedTail b k n)/speed p n) atTop (𝓝 (rate gamma s)) :=
  (counts.fixed_tail_rate gamma_pos.le hf h ((threshold_spec gamma_pos).1.trans_le ht)
    (critical_or_above ht) hk).log_limit h.speed_top

theorem diameter (h : Regime p) (ht : threshold gamma < s)
    (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 s)) (hd : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, 0 < tailProb p k n ∧ 0 < layerMoment p k 1 n ∧
      wideMass p k δ n / tailProb p k n ≤ exp (-(c*speed p n)) ∧
      sizeMass (p n) (k n) (wide (n := n) (k n) δ) / layerMoment p k 1 n ≤ exp (-(c*speed p n)) :=
  counts.diameter gamma_pos.le h ((threshold_spec gamma_pos).1.trans ht) (supercritical ht) hk hd

theorem fixed_diameter (h : Regime p) (hf : FixedSize p b) (ht : threshold gamma < s)
    (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 s)) (hd : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, 0 < fixedTail b k n ∧ 0 < fixedMean b k n ∧
      fixedProb (b n) (wide (n := n) (k n) δ) / fixedTail b k n ≤ exp (-(c*speed p n)) ∧
      fixedSizeMass (b n) (k n) (wide (n := n) (k n) δ) / fixedMean b k n ≤ exp (-(c*speed p n)) :=
  counts.fixed_diameter gamma_pos.le hf h ((threshold_spec gamma_pos).1.trans ht)
    (supercritical ht) hk hd

theorem symmetric_KL (h : Regime p) (ht : threshold gamma ≤ s)
    (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 s)) :
    Tendsto (fun n => divergence p k n/speed p n) atTop (𝓝 0) ∧
    ∀ b, FixedSize p b → Tendsto (fun n => fixedDivergence b k n/speed p n) atTop (𝓝 0) := by
  have hs := (threshold_spec gamma_pos).1.trans_le ht
  have hu := critical_or_above ht
  exact ⟨counts.entropy_limit gamma_pos.le h hs hu hk,
    fun _ hf => counts.fixed_entropy_limit gamma_pos.le hf h hs hu hk⟩

end
end RandomGrid.Paper
