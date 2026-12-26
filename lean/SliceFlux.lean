import ObservedSlice

/-! Weighted differences at both ends of the same vacancy, measured on the source level. -/
namespace Conditioning.Bridges
open Finset Real Decouple Stein Slices
noncomputable section
variable {α : Type*} [DecidableEq α] [Fintype α] {p : ℝ}
variable {m : ℕ} {ι X : Type*} {A : Action ι X} {i z : ι}
variable (obs : Finset α → X)

def flux (m : ℕ) (val : α → Finset α → ℝ) (f g : Finset α → ℝ) :=
  rate α m * slice univ m (fun s =>
    ∑ x ∈ univ \ s, val x (insert x s) * (f (insert x s) - g s))

variable (w u : Score α)

theorem flux_balance (hm : m < Fintype.card α) (f g : Finset α → ℝ) :
    flux m w.val f g = slice univ (m+1) (fun s => w.incoming s * f s) -
      slice univ m (fun s => vacant w m s * g s) := by
  rw [insert_identity w univ (show m < (univ : Finset α).card by simpa),card_univ]
  simp only [flux,rate,vacant,mul_sub,sum_sub_distrib,level_sub,mul_assoc,sum_mul,level_scale]

theorem flux_diff (hm : m < Fintype.card α) (f g : Finset α → ℝ) :
    flux m (w.val - u.val) f g =
      slice univ (m+1) (fun s => (w.incoming s - u.incoming s) * f s) -
      slice univ m (fun s => (vacant w m s - vacant u m s) * g s) := by
  have he : flux m (w.val - u.val) f g = flux m w.val f g - flux m u.val f g := by
    simp only [flux,Pi.sub_apply,sub_mul,sum_sub_distrib,level_sub,mul_sub]
    exact sub_sub_sub_comm ..
  rw [he,flux_balance w hm,flux_balance u hm]
  simp only [sub_mul,level_sub]
  ring

def linkCost (m : ℕ) (p : ℝ) :=
  targetCost w m p + targetCost u m p + (sourceCost w m p + sourceCost u m p)

theorem flux_center (h : Central α p m) (h' : Central α p (m+1))
    {H : ℝ} (hh : 0 ≤ H) {f g : Finset α → ℝ}
    (hf : ∀ s, |f s| ≤ H) (hg : ∀ s, |g s| ≤ H) :
    |(w.total p - u.total p) * (slice univ (m+1) f - slice univ m g)| ≤
      linkCost w u m p * H + |flux m (w.val - u.val) f g| := by
  obtain ⟨hs,ht⟩ := auxiliary_errors w u h h'
  let L := w.total p - u.total p
  have h₁ := (level_test (m+1) (fun s => w.incoming s - u.incoming s) L hf).trans
    (mul_le_mul_of_nonneg_left ht hh)
  have h₂ := (level_test m (fun s => vacant w m s - vacant u m s) L hg).trans
    (mul_le_mul_of_nonneg_left hs hh)
  rw [flux_diff w u h'.valid]
  unfold linkCost
  unfold L at h₁ h₂
  rw [abs_le] at h₁ h₂ ⊢
  generalize slice univ (m+1) (fun s => (w.incoming s - u.incoming s) * f s) = x at *
  generalize slice univ m (fun s => (vacant w m s - vacant u m s) * g s) = y at *
  constructor <;> linarith only [h₁,h₂,le_abs_self (x-y),neg_le_abs (x-y)]

variable {I : List ι} {a b c : ℝ}
def FluxBound (A : Action ι X) (z : ι) (I : List ι) (m : ℕ) (p b c : ℝ) :=
  ∀ (f : X → ℝ) (V W : ℝ), 0 ≤ V → 0 ≤ W → Slope A z f V →
    (∀ j ∈ I, Slope A j f W) →
    |flux m (w.val-u.val) (f ∘ obs) (move A z 1 f ∘ obs)| ≤
      (w.total p - u.total p) * (b*V + c*W)

theorem score_link (h : Central α p m) (h' : Central α p (m+1))
    (hl : u.total p < w.total p) (ha : linkCost w u m p ≤ (w.total p-u.total p)*a)
    (hs : FluxBound obs w u A z I m p b c) :
    Link A (law obs (m+1)) (law obs m) z I a b c := by
  intro f H V W hh hv hw hf hz hi
  have he : 0 < w.total p - u.total p := sub_pos.mpr hl
  have ht := flux_center w u h h' hh (f := f ∘ obs) (g := move A z 1 f ∘ obs)
    (fun _ => hf _) (fun _ => hf _)
  rw [abs_mul,abs_of_pos he] at ht
  apply le_of_mul_le_mul_left _ he
  exact ht.trans ((add_le_add (mul_le_mul_of_nonneg_right ha hh)
    (hs f V W hv hw hz hi)).trans_eq (by ring))

end
end Conditioning.Bridges
