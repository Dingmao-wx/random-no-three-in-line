import WitnessReset

/-! Independent choices of the arrival weight and the weight after deleting a witness. -/
namespace Conditioning.Bridges
open Finset Real Decouple Stein Slices
noncomputable section
open scoped Classical
variable {α : Type*} [DecidableEq α] [Fintype α] {m K J B k S : ℕ}
variable {p a b c d t R δ : ℝ}
variable (H : Finset (Finset α)) (r : Finset α → ℕ)
variable (G : Links α K) (w v : Score α)

def resetCost (v : Score α) (K : ℕ) (p d x : ℝ) :=
  (K:ℝ) * (x*d + 55296*((Fintype.card α:ℝ) * (p * secondBudget v p)) / d)

theorem reset_cut (hs : Resets G w v) (h : Central α p m) (hd : 0 < d)
    (f g : Finset α → ℝ) {a : ℝ} (ha : slice univ m g ≤ a)
    (hf : ∀ s, f s ≤ K * (g s*d + loadSum G w s / d)) :
    slice univ m f ≤ resetCost v K p d a := by
  refine (level_mono (m := m) fun s _ => hf s).trans ?_
  simp only [resetCost,mul_comm (g _),div_eq_inv_mul,level_scale,level_add]
  rw [mul_comm a]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ha hd.le)
    (mul_le_mul_of_nonneg_left (reset_slice G w v hs h) (by positivity))) (Nat.cast_nonneg _)

variable {ι X : Type*} {A : Action ι X} {z : ι} {I : List ι}
variable (view : ℕ → Finset α → X)

theorem reset_move (hd : Display view A z I) (hr : Monotone r) (he : ExtendsFree H w)
    (h : Central α p m) (hs : Resets G w v) (hg : Detects H G w) (hc : Certified G w r)
    (hd' : 0 < d) (ht : 0 < t)
    (hb : rate α m * resetCost v K p d (1024 * avg p univ (height r)) ≤ gap H w p * b)
    (hw : rate α m * resetCost v K p t (2048 * (freeWeight H univ).total p) ≤ gap H w p * c) :
    FluxBound (observe H r view) w (freeWeight H univ) A z I m p b c := by
  have hf : slice univ m (failure r w) ≤ resetCost v K p d (1024 * avg p univ (height r)) := by
    refine reset_cut G w v hs h hd' _ (height r) ?_ (failure_le r G w hc hd')
    exact up_slice h (fun _ => Nat.cast_nonneg _) (fun _ _ h' => Nat.cast_le.mpr (hr h'))
  have hl := reset_cut G w v hs h ht _ _ (incoming_slice (freeWeight H univ) h)
    (damage_le H G w hg ht)
  intro f V W hv hw' hz hi
  have hh := flow_le (auxiliary_step H r view w hd hc.1 he hv hw' hz hi) m
  rw [flow_add,flow_scale,flow_scale] at hh
  have h₁ := (mul_le_mul_of_nonneg_left hf (rate_nn α m)).trans hb
  have h₂ := (mul_le_mul_of_nonneg_left hl (rate_nn α m)).trans hw
  exact hh.trans ((add_le_add (mul_le_mul_of_nonneg_left h₁ hv)
    (mul_le_mul_of_nonneg_left h₂ hw')).trans_eq (by unfold gap; ring))

structure ResetData (m : ℕ) (p R d t a b c : ℝ) : Prop where
  start : Central α p m
  finish : Central α p (m+1)
  rank : RankOf H r
  legal : ∀ x, Legal H {x}
  extendsFree : ExtendsFree H w
  detects : Detects H G w
  resets : Resets G w v
  gapPos : 0 < gap H w p
  dPos : 0 < d
  tPos : 0 < t
  endpoint : linkCost w (freeWeight H univ) m p ≤ gap H w p * a
  failureCost : rate α m * resetCost v K p d (1024 * avg p univ (height r)) ≤ gap H w p * b
  damageCost : rate α m * resetCost v K p t (2048 * (freeWeight H univ).total p) ≤ gap H w p * c
  normalRank : 1024 * avg p univ (height r) ≤ ((m:ℝ)+1)*b
  normalCount : ordinaryCount H m p R ≤ ((m:ℝ)+1)*c

variable {H r G w v}
def resetMoves (D : ResetData H r G w v m p R d t a b c)
    (L : Links α J) (hd : Detects H L (white α)) (hr : ∀ y, row L y ≤ R)
    (hv : Display view A z I) : Moves (observe H r view) A z I m p a b c where
  start := D.start
  finish := D.finish
  upper := w
  lower := freeWeight H univ
  gap := sub_pos.mp D.gapPos
  budget := D.endpoint
  shift := reset_move H r G w v view hv (rank_mono H r D.rank) D.extendsFree D.start
    D.resets D.detects (detect_certifies H r D.rank D.legal G w D.detects)
    D.dPos D.tPos D.failureCost D.damageCost
  ordinary := ordinary_move H r view hv D.start D.finish (rank_mono H r D.rank)
    (rank_unit H r D.rank) (rank_delete H r D.rank) L hd hr D.normalRank D.normalCount

end
end Conditioning.Bridges
