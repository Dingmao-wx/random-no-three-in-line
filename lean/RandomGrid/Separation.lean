import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! A separation principle for continuous payoffs. A failed pointwise
lower bound produces one probability measure controlling every test. -/
namespace RandomGrid.Envelope
open Set MeasureTheory
open scoped CompactlySupported
noncomputable section
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    {S : Set C(X,ℝ)}

def minorants (S : Set C(X,ℝ)) := {g : C(X,ℝ) | ∃ f ∈ S, ∀ x, g x < f x}

def Mixes (S : Set C(X,ℝ)) :=
  ∀ f ∈ S, ∀ g ∈ S, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b = 1 →
    ∃ h ∈ S, ∀ x, a*f x+b*g x ≤ h x

theorem minorants_open (S : Set C(X,ℝ)) : IsOpen (minorants S) := by
  rw [Metric.isOpen_iff]
  rintro g ⟨f,hf,hg⟩
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (f := fun x => f x - g x) (f.continuous.sub g.continuous).continuousOn
  refine ⟨f x-g x,sub_pos.mpr (hg x),?_⟩
  intro k hk
  refine ⟨f,hf,fun y => ?_⟩
  have hi := (ContinuousMap.dist_apply_le_dist y).trans_lt (Metric.mem_ball.mp hk)
  rw [Real.dist_eq] at hi
  have hy : f x-g x ≤ f y-g y := hx (mem_univ y)
  linarith [(abs_lt.mp hi).2]

omit [CompactSpace X] [Nonempty X] in
theorem minorants_convex (hs : Mixes S) : Convex ℝ (minorants S) := by
  rintro u ⟨f,hf,hu⟩ v ⟨g,hg,hv⟩ a b ha hb he
  obtain ⟨h,hh,hl⟩ := hs f hf g hg a b ha hb he
  refine ⟨h,hh,fun x => lt_of_lt_of_le ?_ (hl x)⟩
  change a*u x+b*v x < a*f x+b*g x
  rcases ha.eq_or_lt with hz|hz
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hu x).le ha)
      (mul_lt_mul_of_pos_left (hv x) (by linarith))
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hu x) hz)
      (mul_le_mul_of_nonneg_left (hv x).le hb)

theorem separating_state (hs : Mixes S) (hz : 0 ∈ S) {c : ℝ} (hc : 0 ≤ c)
    (hfail : ¬ ∃ f ∈ S, ∀ x, c < f x) :
    ∃ L : C(X,ℝ) →ₗ[ℝ] ℝ, L 1 = 1 ∧ (∀ g, 0 ≤ g → 0 ≤ L g) ∧ ∀ f ∈ S, L f ≤ c := by
  have hd : c • (1 : C(X,ℝ)) ∉ minorants S := by
    rintro ⟨f,hf,hg⟩
    exact hfail ⟨f,hf,fun x => by simpa using hg x⟩
  obtain ⟨L,hL⟩ := geometric_hahn_banach_open_point (minorants_convex hs) (minorants_open _) hd
  have hu : ∀ g ∈ minorants S, L g < c*L 1 := by
    simpa only [map_smul,smul_eq_mul] using hL
  have hp : 0 < L 1 := by
    have h := hu (-1) ⟨0,hz,by intro x; simp⟩
    rw [map_neg] at h
    by_contra! hn
    linarith [mul_nonpos_of_nonneg_of_nonpos hc hn]
  refine ⟨(L 1)⁻¹ • L.toLinearMap,?_,?_,?_⟩
  · exact inv_mul_cancel₀ hp.ne'
  · intro g hg
    change 0 ≤ (L 1)⁻¹ * L g
    apply mul_nonneg (by positivity)
    by_contra! hn
    let t := ((c+1)*L 1)/(-L g)
    have ht : 0 ≤ t := by unfold t; have : 0 < -L g := neg_pos.mpr hn; positivity
    have hh := hu (-1 - t • g) ⟨0,hz,by
      intro x
      change -1 - t*g x < 0
      linarith [mul_nonneg ht (show 0 ≤ g x from hg x)]⟩
    rw [map_sub,map_neg,map_smul,smul_eq_mul] at hh
    have he : t*(-L g) = (c+1)*L 1 := div_mul_cancel₀ _ (neg_ne_zero.mpr hn.ne)
    linarith
  · intro f hf
    change (L 1)⁻¹ * L f ≤ c
    rw [inv_mul_le_iff₀ hp]
    by_contra! hn
    let ε := (L f-L 1*c)/L 1
    have he : 0 < ε := div_pos (sub_pos.mpr hn) hp
    have hh := hu (f - ε • 1) ⟨f,hf,by
      intro x
      change f x - ε*1 < f x
      linarith⟩
    rw [map_sub,map_smul,smul_eq_mul] at hh
    have ht : ε*L 1 = L f-L 1*c := div_mul_cancel₀ _ hp.ne'
    linarith

variable [T2Space X] [MeasurableSpace X] [BorelSpace X]

omit [Nonempty X] in
theorem state_measure (L : C(X,ℝ) →ₗ[ℝ] ℝ) (h₁ : L 1 = 1) (hp : ∀ g, 0 ≤ g → 0 ≤ L g) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ ∀ f : C(X,ℝ), (∫ x, f x ∂μ) = L f := by
  let U : (X →C_c ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => L f.toContinuousMap
      map_add' := fun f g => map_add L f.toContinuousMap g.toContinuousMap
      map_smul' := fun a f => map_smul L a f.toContinuousMap }
  have hu : ∀ f, 0 ≤ f → 0 ≤ U f := fun f hf => hp f.toContinuousMap (fun x => hf x)
  let μ := RealRMK.rieszMeasure hu
  have hm (f : C(X,ℝ)) : (∫ x, f x ∂μ) = L f :=
    RealRMK.integral_rieszMeasure hu ⟨f,HasCompactSupport.of_compactSpace _⟩
  refine ⟨μ,⟨?_⟩,hm⟩
  have hh := (hm 1).trans h₁
  simp only [ContinuousMap.one_apply,integral_const,smul_eq_mul,mul_one,Measure.real] at hh
  exact (ENNReal.toReal_eq_one_iff _).mp hh

theorem alternative (hs : Mixes S) (hz : 0 ∈ S) {c : ℝ} (hc : 0 ≤ c)
    (hfail : ¬ ∃ f ∈ S, ∀ x, c < f x) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ ∀ f ∈ S, (∫ x, f x ∂μ) ≤ c := by
  obtain ⟨L,h₁,hp,hf⟩ := separating_state hs hz hc hfail
  obtain ⟨μ,hμ,he⟩ := state_measure L h₁ hp
  exact ⟨μ,hμ,fun f h => (he f).trans_le (hf f h)⟩

end
end RandomGrid.Envelope
