import MarkedStrip

/-! Weak convergence of the intensity against continuously varying bounded tests.
The improper integral is taken over a common increasing normal cutoff. -/
namespace Conditioning.Square
open Finset Real Filter Topology MeasureTheory RandomGrid
noncomputable section
open scoped Classical
variable {n : ℕ} {d : ℕ → ℝ} {v T : ℝ}


theorem truncate_limit {x : ℕ → ℝ} {u : ℝ → ℕ → ℝ} {b : ℝ → ℕ → ℝ}
    {G B : ℝ → ℝ} (hu : ∀ T ≥ 0, Tendsto (u T) atTop (𝓝 (G T)))
    (hb : ∀ T ≥ 0, Tendsto (b T) atTop (𝓝 (B T))) (hz : Tendsto B atTop (𝓝 0))
    (he : ∀ T ≥ 0, ∀ᶠ n in atTop, |x n - u T n| ≤ b T n) :
    Tendsto G atTop (𝓝 (limUnder atTop G)) ∧ Tendsto x atTop (𝓝 (limUnder atTop G)) := by
  have hc : CauchySeq x := by
    refine Metric.cauchySeq_iff.mpr ?_
    intro ε hε
    obtain ⟨s,hs,ht⟩ := ((eventually_ge_atTop (0:ℝ)).and
      (hz.eventually_lt_const (show (0:ℝ) < ε/4 by positivity))).exists
    have ha : ∀ᶠ n in atTop, dist (x n) (G s) < ε/2 := by
      filter_upwards [he s hs,(hb s hs).eventually_lt_const ht,
        Metric.tendsto_nhds.mp (hu s hs) (ε/4) (by positivity)] with n hn hn' hn''
      rw [← Real.dist_eq] at hn
      exact (dist_triangle (x n) (u s n) (G s)).trans_lt (by linarith)
    obtain ⟨N,hN⟩ := eventually_atTop.1 ha
    refine ⟨N,fun i hi j hj => (dist_triangle_right (x i) (x j) (G s)).trans_lt ?_⟩
    linarith [hN i hi,hN j hj]
  obtain ⟨l,hl⟩ := cauchySeq_tendsto_of_complete hc
  have ht : Tendsto G atTop (𝓝 l) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [eventually_ge_atTop (0:ℝ),hz.eventually_lt_const hε] with t ht ht'
    rw [dist_comm,Real.dist_eq]
    exact (le_of_tendsto_of_tendsto ((hl.sub (hu t ht)).abs) (hb t ht) (he t ht)).trans_lt ht'
  rw [ht.limUnder_eq]
  exact ⟨ht,hl⟩

def intensity (v : ℝ) (g : Mark → ℝ) :=
  limUnder atTop fun T => ∑ i, sideIntegral v T g i

def markedTest (n : ℕ) (p : ℝ) (f : Mark → ℝ) :=
  ∑ x : Point n, siteProb p x * f (markPoint x)

def cutoffError (n : ℕ) (p T : ℝ) :=
  regionMean (boundaryBand n T)ᶜ p +
    (4 * regionMean (stripSites n T 1) p - regionMean (boundaryBand n T) p)

theorem cutoff_bound {p : ℝ} (hp : ∀ x : Point n, 0 ≤ siteProb p x)
    {f : Mark → ℝ} (hf : ∀ z, |f z| ≤ 1) (T : ℝ) :
    |markedTest n p f - ∑ i, rawTest i n p T f| ≤ cutoffError n p T := by
  let V := boundaryBand n T
  let a (x : Point n) := siteProb p x * f (markPoint x)
  let r (i : Fin 4) := regionMean (stripSites n T 1) p - regionMean (markedSide n i T 1) p
  have he : cutoffError n p T = regionMean Vᶜ p + ∑ i, r i := by
    simp only [r,cutoffError,sum_sub_distrib,marked_sum,sum_const,nsmul_eq_mul,
      card_univ,Fintype.card_fin,Nat.cast_ofNat,V]
  have h₁ : |markedTest n p f - ∑ x ∈ V, a x| ≤ regionMean Vᶜ p := by
    change |(∑ x, a x) - _| ≤ _
    rw [← sum_add_sum_compl V a,add_sub_cancel_left,region_mean]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    unfold a
    rw [abs_mul,abs_of_nonneg (hp x)]
    exact mul_le_of_le_one_right (hp x) (hf _)
  rw [he]
  refine (abs_sub_le _ (∑ x ∈ V, a x) _).trans (add_le_add h₁ ?_)
  rw [← sum_fiberwise V nearest a,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  let w (x : Point n) := siteProb p x * f (i,normal i x,tangent i x)
  have he' : V.filter (fun x => nearest x = i) = (rawSide n i T 1).filter
      (fun x => nearest x = i) := by
    ext x
    simp only [V,rawSide,mem_filter,mem_univ,true_and,tangent_lt,and_true,nearest_band]
    by_cases h : nearest x = i <;> simp [h]
  rw [he',show (∑ x ∈ (rawSide n i T 1).filter (fun x => nearest x = i), a x) =
      ∑ x ∈ (rawSide n i T 1).filter (fun x => nearest x = i), w x from
        sum_congr rfl fun x hx => by simp [a,w,markPoint,(mem_filter.mp hx).2]]
  unfold r
  rw [omitted_mean,abs_sub_comm,rawTest]
  change |(∑ x ∈ rawSide n i T 1, w x) - _| ≤ _
  rw [← sum_filter_add_sum_filter_not (rawSide n i T 1) (fun x => nearest x = i) w,
    add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  unfold w
  rw [abs_mul,abs_of_nonneg (hp x)]
  exact mul_le_of_le_one_right (hp x) (hf _)

theorem moving_intensity (hd : ∀ᶠ n in atTop, 0 ≤ d n)
    (hv : Tendsto (fun n => windowCoord n (d n)) atTop (𝓝 v))
    {f : ℕ → Mark → ℝ} {g : Mark → ℝ} (hf : ∀ᶠ n in atTop, ∀ z, |f n z| ≤ 1)
    (h : Moving f g) :
    Tendsto (fun T => ∑ i, sideIntegral v T g i) atTop (𝓝 (intensity v g)) ∧
    Tendsto (fun n => markedTest n (d n/n) (f n)) atTop (𝓝 (intensity v g)) := by
  refine truncate_limit (u := fun T n => ∑ i, rawTest i n (d n/n) T (f n))
    (b := fun T n => cutoffError n (d n/n) T)
    (B := fun T => edgeK criticalC * Real.exp (-v) * Real.exp (-T))
    (fun T _ => tendsto_finset_sum univ (fun i _ => raw_limit hd hv hf h i T)) ?_ ?_ ?_
  · intro T hT
    have he := ((critical_strip hd hv hT (show (1:ℝ) ∈ Set.Icc 0 1 by simp)).const_mul 4).sub
      (critical_band hd hv hT)
    simpa only [sub_self,add_zero] using (normal_tail hd hv hT).1.add he
  · simpa only [mul_zero] using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul
      (edgeK criticalC * Real.exp (-v))
  · intro T _
    filter_upwards [site_eventual (half_pos critical_pos) (window_compact hd hv),hf] with n hn hh
    exact cutoff_bound (fun x => (hn x).1) hh T

end
end Conditioning.Square
