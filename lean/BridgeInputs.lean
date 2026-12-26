import BridgeEquation

/-! Derive the one-step inequalities from two laws and three types of arrival. -/
namespace Conditioning.Bridges
open Finset Real
noncomputable section
variable {ι X : Type*}
variable {A : Action ι X} {P R : (X → ℝ) →ₗ[ℝ] ℝ} {I : List ι} {z i : ι}
  {a b c d e μ : ℝ}

def Link (A : Action ι X) (P R : (X → ℝ) →ₗ[ℝ] ℝ) (z : ι) (I : List ι)
    (a b c : ℝ) := ∀ (f : X → ℝ) (H V W : ℝ), 0 ≤ H → 0 ≤ V → 0 ≤ W →
    Bounded f H → Slope A z f V → (∀ j ∈ I, Slope A j f W) →
    |P f - R (move A z 1 f)| ≤ a*H + b*V + c*W

def Ordinary (A : Action ι X) (P R : (X → ℝ) →ₗ[ℝ] ℝ) (z : ι) (I : List ι)
    (b c : ℝ) := ∀ (f : X → ℝ) (V W : ℝ), 0 ≤ V → 0 ≤ W →
    Slope A z f V → (∀ j ∈ I, Slope A j f W) → |P f - R f| ≤ b*V + c*W

def Free (u : Coordinate A i) (R P : (X → ℝ) →ₗ[ℝ] ℝ) (z : ι) (μ d : ℝ) :=
  ∀ (f : X → ℝ) (H : ℝ), 0 ≤ H → Bounded f H →
    |μ*R (move A z 1 (move A i 1 f)) - P (times u.N f)| ≤ μ*(d*H)

def Centered (u : Coordinate A i) (P : (X → ℝ) →ₗ[ℝ] ℝ) (μ e : ℝ) :=
  ∀ (f : X → ℝ) (H : ℝ), 0 ≤ H → Bounded f H →
    |P (times u.N f) - μ*P f| ≤ μ*(e*H)

theorem slope_move {f : X → ℝ} {D : ℝ} (h : Slope A i f D) (j : ι) :
    Slope A i (move A j 1 f) D := by
  intro x
  rw [move,move,A.commute]
  exact h _

theorem link_error (h : Link A P R z I a b c) (u : Coordinate A i)
    (hm : 0 < μ) (hf : Free u R P z μ d)
    {f : X → ℝ} {H V W : ℝ} (hh : 0 ≤ H) (hv : 0 ≤ V) (hw : 0 ≤ W)
    (hB : Bounded f H) (hz : Slope A z f V) (hi : ∀ j ∈ I, Slope A j f W) :
    |μ*P (move A i 1 f) - P (times u.N f)| ≤ μ*((a+d)*H + b*V + c*W) := by
  have h₁ := h (move A i 1 f) H V W hh hv hw (fun _ => hB _) (slope_move hz _)
    (fun j hj => slope_move (hi j hj) _)
  have h₂ := hf f H hh hB
  rw [abs_le] at h₁ h₂ ⊢
  have h₃ := mul_le_mul_of_nonneg_left h₁.1 hm.le
  have h₄ := mul_le_mul_of_nonneg_left h₁.2 hm.le
  constructor <;> linarith only [h₂,h₃,h₄]

theorem link_equation (h : Link A P R z I a b c) (u : Coordinate A i)
    (hm : 0 < μ) (hf : Free u R P z μ d) :
    Equation u P (z::I) μ (μ*(a+d)) (μ*(b+c)) := by
  intro g H D hh hd hg hs
  exact (link_error h u hm hf hh hd hd hg (hs z (by simp))
    (fun j hj => hs j (List.mem_cons_of_mem z hj))).trans_eq (by ring)

theorem link_balance (h : Link A P R z I a b c) (ho : Ordinary A P R z I b c)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hi : ∀ j ∈ I, ∃ (u : Coordinate A j) (ν : ℝ), 0 < ν ∧ Free u R P z ν d ∧
      Centered u P ν e) : Balance A P z I (a+d+e) (2*b) (2*c) := by
  intro j hj f H V W hh hv hw hB hz hs
  rcases List.mem_cons.mp hj with hj|hj
  · subst j
    have h₁ := h f H V W hh hv hw hB hz hs
    have h₂ := ho (move A z 1 f) V W hv hw (slope_move hz _)
      (fun j hj => slope_move (hs j hj) _)
    rw [abs_le] at h₁ h₂ ⊢
    constructor <;> linarith only [h₁,h₂,mul_nonneg hd hh,mul_nonneg he hh]
  obtain ⟨u,ν,hm,hf,ht⟩ := hi j hj
  have h₁ := link_error h u hm hf hh hv hw hB hz hs
  have h₂ := ht f H hh hB
  apply le_of_mul_le_mul_left _ hm
  rw [← abs_of_pos hm,← abs_mul,abs_of_pos hm,mul_sub]
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂,mul_nonneg hm.le (mul_nonneg hb hv),
    mul_nonneg hm.le (mul_nonneg hc hw)]

end
end Conditioning.Bridges
