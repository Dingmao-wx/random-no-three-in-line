import AuxiliaryLoss

/-! Subtract the free score before charging movement. Ordinary and auxiliary
motions have separate costs for a change of rank and a change of counts. -/
namespace Conditioning.Bridges
open Finset Real Decouple Stein Slices
noncomputable section
variable {α : Type*} [DecidableEq α] [Fintype α] {p : ℝ}
variable {m K : ℕ} (H : Finset (Finset α))
variable (r : Finset α → ℕ)
variable {ι X : Type*} {A : Action ι X} {z : ι} {I : List ι}
variable (view : ℕ → Finset α → X)

variable (w : Score α) {a b c d t : ℝ}

def ExtendsFree : Prop :=
  ∀ s x, x ∉ s → x ∈ iso H (insert x s) → w.val x (insert x s) = 1

def gap (p : ℝ) := w.total p - (freeWeight H univ).total p

theorem auxiliary_step (hd : Display view A z I) (hu : UnitRank r) (he : ExtendsFree H w)
    {f : X → ℝ} {V W : ℝ} (hv : 0 ≤ V) (hw : 0 ≤ W)
    (hz : Slope A z f V) (hi : ∀ j ∈ I, Slope A j f W)
    (s : Finset α) (x : α) (hx : x ∉ s) :
    |(w.val - (freeWeight H univ).val) x (insert x s) *
      (f (observe H r view (insert x s)) - move A z 1 f (observe H r view s))| ≤
      V * (w.val x (insert x s) * |height r (insert x s) - ↑(r s+1)|) +
      W * (w.val x (insert x s) * (removed H s x).card) := by
  have hn := w.pos x (insert x s)
  simp only [Pi.sub_apply]
  by_cases hf : x ∈ iso H (insert x s)
  · have hh : (freeWeight H univ).val x (insert x s) = 1 := by simp [freeWeight,hf]
    rw [hh,he s x hx hf,sub_self,zero_mul,abs_zero]
    positivity
  have hh : (freeWeight H univ).val x (insert x s) = 0 := by simp [freeWeight,hf]
  have h := step_cost H r view hd hz hw hi s x (k := r s + 1)
    (by rcases hu s x with h|h <;> simp [h])
  rw [hh,zero_add,hd.1] at h
  rw [hh,sub_zero,abs_mul,abs_of_nonneg hn]
  refine (mul_le_mul_of_nonneg_left h hn).trans_eq ?_
  ring

theorem auxiliary_move (hd : Display view A z I) (hr : Monotone r) (he : ExtendsFree H w)
    (h : Central α p m) (G : Links α K) (hg : Detects H G w) (hc : Certified G w r)
    (hd' : 0 < d) (ht : 0 < t)
    (hb : rate α m * cost w K p d (1024 * avg p univ (height r)) ≤ gap H w p * b)
    (hw : rate α m * cost w K p t (2048 * (freeWeight H univ).total p) ≤ gap H w p * c) :
    FluxBound (observe H r view) w (freeWeight H univ) A z I m p b c := by
  intro f V W hv hw' hz hi
  have hh := flow_le (auxiliary_step H r view w hd hc.1 he hv hw' hz hi) m
  rw [flow_add,flow_scale,flow_scale] at hh
  have h₁ := (mul_le_mul_of_nonneg_left (rank_failure r G w h hc hr hd') (rate_nn α m)).trans hb
  have h₂ := (mul_le_mul_of_nonneg_left (auxiliary_damage H G w h hg ht) (rate_nn α m)).trans hw
  exact hh.trans ((add_le_add (mul_le_mul_of_nonneg_left h₁ hv)
    (mul_le_mul_of_nonneg_left h₂ hw')).trans_eq (by unfold gap; ring))

def certifiedMoves (hd : Display view A z I)
    (h : Central α p m) (h' : Central α p (m+1))
    (hr : Monotone r) (hrd : Deletion (height r)) (he : ExtendsFree H w)
    (G : Links α K) (hg : Detects H G w) (hc : Certified G w r)
    {K' : ℕ} (G' : Links α K') (hg' : Detects H G' (white α))
    {R : ℝ} (hR : ∀ y, row G' y ≤ R)
    (hl : 0 < gap H w p) (ha : linkCost w (freeWeight H univ) m p ≤ gap H w p * a)
    (hd' : 0 < d) (ht : 0 < t)
    (hb : rate α m * cost w K p d (1024 * avg p univ (height r)) ≤ gap H w p * b)
    (hw : rate α m * cost w K p t (2048 * (freeWeight H univ).total p) ≤ gap H w p * c)
    (ho : 1024 * avg p univ (height r) ≤ ((m:ℝ)+1)*b)
    (hi : ordinaryCount H m p R ≤ ((m:ℝ)+1)*c) :
    Moves (observe H r view) A z I m p a b c where
  start := h
  finish := h'
  upper := w
  lower := freeWeight H univ
  gap := sub_pos.mp hl
  budget := ha
  shift := auxiliary_move H r view w hd hr he h G hg hc hd' ht hb hw
  ordinary := ordinary_move H r view hd h h' hr hc.1 hrd G' hg' hR ho hi

end
end Conditioning.Bridges
