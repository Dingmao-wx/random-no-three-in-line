import SliceExchange

/-! The offset may depend on the entire count vector. An arbitrary
postprocessing of the corrected rank is allowed, including reduction modulo q. -/
namespace Conditioning.Bridges
open Filter Topology Finset Real Decouple Stein Slices
noncomputable section
open scoped Classical
variable {α : Type*} [DecidableEq α] [Fintype α] {m B k S : ℕ}
variable {p a b c δ A : ℝ}
variable {H : Finset (Finset α)} {r : Finset α → ℕ} {w : Score α}
variable {U : List (Finset α)} {F : Finset α} {f : ℕ → List ℕ → ℝ}

variable {K E : ℝ} {ψ : List ℕ → ℤ} {readout : ℤ → ℕ}

def adjusted (H : Finset (Finset α)) (r : Finset α → ℕ) (U : List (Finset α))
    (ψ : List ℕ → ℤ) (readout : ℤ → ℕ) (s : Finset α) :=
  readout ((r s:ℤ) + ψ (hCounts H U s))

def OffsetLip (K : ℝ) (ψ : List ℕ → ℤ) := CountLip K (fun t => (ψ t:ℝ))

def JointBound (H : Finset (Finset α)) (r : Finset α → ℕ) (p : ℝ)
    (m : ℕ) (U : List (Finset α)) (E : ℝ) :=
  ∀ f : ℕ → List ℕ → ℝ, (∀ i t, |f i t| ≤ 1) → |hGap H r p m U f| ≤ E

set_option maxHeartbeats 700000 in
theorem adjusted_joint (D : ListMoves H r m p a b c) (hp : 0 ≤ p) (ha : 0 ≤ a)
    (hm : 0 < hMean H univ p) (hs : U.Pairwise Disjoint)
    (hK : 0 < K) (hψ : OffsetLip K ψ)
    (h : JointBound H r p (m+1) U E) (readout : ℤ → ℕ) :
    JointBound H (adjusted H r U ψ readout) p (m+1) U
      (2*E + a*(K*√(2*hMean H univ p)) + 4*b) := by
  intro f hf
  let Q := hProduct H p U
  let P := slice (univ : Finset α) (m+1)
  let F := fun (i : ℕ) (t : List ℕ) => f (readout ((i:ℤ)+ψ t)) t
  let G := fun (i : ℕ) (u : List ℕ) => f (readout ((i:ℤ)+ψ u))
  let Y := fun (i : ℕ) (u : List ℕ) => Q (G i u)
  have hu : p ≤ 1 := by linarith [D.upper]
  have hY : ∀ i u, |Y i u| ≤ 1 := fun _ _ => product_unit H U hp hu (hf _)
  have h1 := h F (fun _ _ => hf _ _)
  have h2 := h Y hY
  obtain ⟨J⟩ := D.family [] (by simp)
  have hj := J.finish.valid
  have h3 : |P (fun s => Q (F (r s))) - P (fun s => Q (Y (r s)))| ≤
      a*(K*√(2*hMean H univ p)) + 4*b := by
    let X := fun t => P (fun s => F (r s) t)
    let Z := fun u t => P (fun s => G (r s) u t)
    have he : P (fun s => Q (F (r s))) = Q X :=
      product_slice hp hu _ (g := fun s => F (r s)) (fun _ _ => hf _ _)
    have he' : P (fun s => Q (Y (r s))) = Q (fun u => Q (Z u)) := by
      refine (product_slice (H := H) (U := U) hp hu (m+1)
        (g := fun s => Y (r s)) (fun _ => hY _)).trans ?_
      apply congrArg Q
      funext u
      exact product_slice hp hu _ (g := fun s => G (r s) u) (fun _ => hf _)
    rw [he,he']
    refine product_pair hp hu hs hm hK hψ ha
      (fun _ => level_unit hj (fun _ => hf _ _))
      (fun _ _ => level_unit hj (fun _ => hf _ _)) ?_
    intro u t
    exact integer_translation D (ψ t) (ψ u) (g := fun z => f (readout z) t) (fun _ => hf _ _)
  change |P (fun s => F (r s) (hCounts H U s)) - P (fun s => Y (r s) (hCounts H U s))| ≤ _
  change |P (fun s => F (r s) (hCounts H U s)) - P (fun s => Q (F (r s)))| ≤ E at h1
  change |P (fun s => Y (r s) (hCounts H U s)) - P (fun s => Q (Y (r s)))| ≤ E at h2
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith only [h1,h2,h3]

theorem joint_distance (h : JointBound H r p m U E) :
    hDistance H r p m U ≤ E := by
  unfold hDistance
  exact slice_conditional _ _ _ (Q := hProduct H p U) h

theorem corrected_bound (D : ListMoves H r m p a b c)
    (T : ChannelBounds H m B k p a b c A δ)
    (hm : 0 < hMean H univ p) (hs : U.Pairwise Disjoint)
    (hK : 0 < K) (hψ : OffsetLip K ψ)
    (h : JointBound H r p (m+1) U E) (readout : ℤ → ℕ) :
    JointBound H (adjusted H r U ψ readout) p (m+1) U
      (2*E + 2*K*A + 4*δ^2) := by
  obtain ⟨J⟩ := D.family [] (by simp)
  have hn : (univ : Finset α).Nonempty := card_pos.mp (by
    rw [card_univ]
    exact (Nat.succ_pos m).trans_le J.finish.valid)
  have hq : √(2*hMean H univ p) ≤ 2*√(hMean H univ p) := by
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow,Real.sq_sqrt hm.le]
    exact ⟨by positivity,by linarith⟩
  have he : a*(K*√(2*hMean H univ p)) ≤ 2*K*A := by
    have hx := T.ha
    linarith only [mul_le_mul_of_nonneg_left (T.endpoint _ hn) hK.le,
      mul_le_mul_of_nonneg_left hq (show 0 ≤ a*K by positivity)]
  intro f hf
  exact (adjusted_joint D T.hp.le T.ha hm hs hK hψ h readout f hf).trans
    (add_le_add (add_le_add le_rfl he) (by linarith only [T.small]))

end
end Conditioning.Bridges
