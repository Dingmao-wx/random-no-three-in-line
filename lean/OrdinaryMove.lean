import IsolateView

/-! Ordinary insertions compare consecutive uniform levels at the cost of mean rank
and a first moment of the isolate-weighted link rows. -/
namespace Conditioning.Bridges
open Finset Real Decouple Stein Slices
noncomputable section
variable {α : Type*} [DecidableEq α] [Fintype α] {p : ℝ}
variable {m K : ℕ} (H : Finset (Finset α))
variable (r : Finset α → ℕ)
variable {ι X : Type*} {A : Action ι X} {z : ι} {I : List ι}
variable (view : ℕ → Finset α → X)

variable {f : X → ℝ} {V W b c R : ℝ}

theorem step_cost (hd : Display view A z I) (hz : Slope A z f V)
    (hw : 0 ≤ W) (hi : ∀ j ∈ I, Slope A j f W) (s : Finset α) (x : α)
    {k : ℕ} (hs : r (insert x s) = k ∨ r (insert x s) = k + 1 ∨ k = r (insert x s) + 1) :
    |f (observe H r view (insert x s)) - f (view k (iso H s))| ≤
      V * |height r (insert x s) - k| +
      W * ((freeWeight H univ).val x (insert x s) + (removed H s x).card) := by
  refine (abs_sub_le _ (f (view k (iso H (insert x s)))) _).trans ?_
  exact add_le_add (rank_cost view hd hz _ hs) (isolate_cost H view hd hw hi k s x)

def UnitRank := ∀ s x, r (insert x s) = r s ∨ r (insert x s) = r s + 1

def ordinaryCount (m : ℕ) (p R : ℝ) :=
  2048 * (freeWeight H univ).total p +
    rate α m * (27648 * (p * (R * (freeWeight H univ).total p)))

theorem flow_damage (m : ℕ) (w : Score α) :
    flow m (fun s x => w.val x (insert x s) * (removed H s x).card) =
      rate α m * slice univ m (damage H w) := rfl

theorem ordinary_move (hd : Display view A z I)
    (h : Central α p m) (h' : Central α p (m+1))
    (hr : Monotone r) (hu : UnitRank r) (hrd : Deletion (height r))
    (G : Links α K) (hg : Detects H G (white α)) (hR : ∀ y, row G y ≤ R)
    (hb : 1024 * avg p univ (height r) ≤ ((m:ℝ)+1)*b)
    (hc : ordinaryCount H m p R ≤ ((m:ℝ)+1)*c) :
    Ordinary A (law (observe H r view) (m+1)) (law (observe H r view) m) z I b c := by
  intro f V W hv hw hz hi
  let g := fun s => f (observe H r view s)
  let gain := fun s x => (freeWeight H univ).val x (insert x s)
  let loss := fun s x => (white α).val x (insert x s) * ((removed H s x).card:ℝ)
  have hm : m < Fintype.card α := h'.valid
  have he (s : Finset α) (x : α) (_ : x ∉ s) :
      |g (insert x s) - g s| ≤ V * (height r (insert x s) - height r s) +
        W * (gain s x + loss s x) := by
    have hh := step_cost H r view hd hz hw hi s x (k := r s)
      ((hu s x).imp_right Or.inl)
    have hle : height r s ≤ height r (insert x s) := Nat.cast_le.mpr (hr (subset_insert ..))
    rw [show (r s:ℝ) = height r s from rfl,abs_of_nonneg (sub_nonneg.mpr hle)] at hh
    simpa only [g,observe,gain,loss,white,one_mul] using hh
  have hh := flow_le he m
  rw [white_flux hm,abs_mul,abs_of_pos (by positivity : (0:ℝ) < m+1),
    flow_add,flow_scale,flow_scale,flow_add] at hh
  have h₁ := (flow_rank r hrd hr h').trans hb
  have h₂ : flow m gain + flow m loss ≤ ((m:ℝ)+1)*c := by
    refine le_trans ?_ hc
    unfold ordinaryCount loss
    rw [flow_damage]
    exact add_le_add (flow_free H hm h') (mul_le_mul_of_nonneg_left
      (ordinary_damage H G h hg hR) (rate_nn ..))
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < m+1 by positivity)
  exact hh.trans ((add_le_add (mul_le_mul_of_nonneg_left h₁ hv)
    (mul_le_mul_of_nonneg_left h₂ hw)).trans_eq (by ring))

end
end Conditioning.Bridges
