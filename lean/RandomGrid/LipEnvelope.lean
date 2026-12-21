import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! Range-preserving Lipschitz approximation on compact metric spaces. -/
namespace RandomGrid.Approximation
open Set MeasureTheory
noncomputable section

theorem lip_envelope {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    {f : X → ℝ} {B ε : ℝ} (hf : Continuous f) (hr : ∀ x, f x ∈ Icc 0 B)
    (he : 0 < ε) : ∃ (g : X → ℝ) (K : ℝ), 0 ≤ K ∧ (∀ x, g x ∈ Icc 0 B) ∧
      (∀ x, |f x-g x| ≤ ε) ∧ ∀ x y, |g x-g y| ≤ K*dist x y := by
  obtain ⟨δ,hd,hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf) ε he
  let K := B/δ
  have hB : 0 ≤ B := (hr (Classical.arbitrary X)).1.trans (hr _).2
  have hk : 0 ≤ K := div_nonneg hB hd.le
  have hex (x : X) : ∃ y : X, ∀ z : X, f z-K*dist x z ≤ f y-K*dist x y := by
    obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
      (f := fun z => f z-K*dist x z) (by fun_prop)
    exact ⟨y,fun z => hy (mem_univ z)⟩
  choose y hy using hex
  let g (x : X) := f (y x)-K*dist x (y x)
  have hl (x : X) : f x ≤ g x := by simpa [g] using hy x x
  have hb (x : X) : g x ≤ f (y x) := sub_le_self _ (mul_nonneg hk dist_nonneg)
  have hh (x z : X) : g x - g z ≤ K*dist x z := by
    have ht := mul_le_mul_of_nonneg_left (dist_triangle z x (y x)) hk
    rw [dist_comm z x] at ht
    unfold g
    linarith only [hy z (y x),ht]
  refine ⟨g,K,hk,fun x => ⟨(hr x).1.trans (hl x),(hb x).trans (hr _).2⟩,?_,?_⟩
  · intro x
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (hl x))]
    by_cases h : dist x (y x) < δ
    · have hi := hu h
      rw [Real.dist_eq] at hi
      linarith [(abs_lt.mp hi).1,hb x]
    have hi := mul_le_mul_of_nonneg_left (le_of_not_gt h) hk
    rw [show K*δ = B from div_mul_cancel₀ _ hd.ne'] at hi
    unfold g
    linarith [(hr (y x)).2,(hr x).1]
  · intro x z
    rw [abs_le]
    exact ⟨by have ht := hh z x; rw [dist_comm] at ht; linarith,hh x z⟩

theorem clip_error {a b B : ℝ} (ha : a ∈ Icc 0 B) :
    |a-max 0 (min b B)| ≤ |a-b| := by
  rcases le_total b B with h|h
  · rw [min_eq_left h]
    rcases le_total 0 b with hb|hb
    · rw [max_eq_right hb]
    rw [max_eq_left hb,sub_zero,abs_of_nonneg ha.1]
    linarith [le_abs_self (a-b)]
  · rw [min_eq_right h,max_eq_right (ha.1.trans ha.2),abs_of_nonpos (sub_nonpos.mpr ha.2)]
    linarith [neg_le_abs (a-b)]

end
end RandomGrid.Approximation
