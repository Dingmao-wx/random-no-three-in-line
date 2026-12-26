import HypergraphOrder
import ResetMoves
import ScaledPrice

/-! A common scale for a suffix of disjoint regions. Use the largest bound
needed for any individual channel, without summing channel errors here. -/
namespace Conditioning.Bridges
open Finset Real Decouple Stein Slices
noncomputable section
open scoped Classical
variable {α : Type*} [DecidableEq α] [Fintype α] {m K J B k S : ℕ}
variable {p a b c d t R δ A : ℝ}
variable (H : Finset (Finset α)) (r : Finset α → ℕ)
variable {G : Links α K} {w v : Score α}
variable {U : List (Finset α)} {F : Finset α} {f : ℕ → List ℕ → ℝ}

structure ChannelBounds (m B k : ℕ) (p a b c A δ : ℝ) : Prop where
  hp : 0 < p
  hb : 0 < B
  ha : 0 ≤ a
  rankNN : 0 ≤ b
  lossNN : 0 ≤ c
  small : b ≤ δ^2
  loss : c*B ≤ δ^2
  amp : 0 ≤ A
  cap : A ≤ 1
  positive : 0 < δ
  limit : δ ≤ 1
  endpoint : ∀ F : Finset α, F.Nonempty → √(hMean H F p)*a ≤ A
  width : ∀ F : Finset α, F.Nonempty → hMean H F p ≤ ((B:ℝ)^k)^2
  source : ∀ F : Finset α, F.Nonempty →
    sourceCost (freeWeight H F) m p ≤ δ*√(hMean H F p)
  target : ∀ F : Finset α, F.Nonempty →
    targetCost (freeWeight H F) m p ≤ 20000*√(hMean H F p)

theorem scale_channel {x y u : ℝ} (hx : 0 < x) (hy : x ≤ y) (hu : 0 ≤ u) :
    u*√y ≤ y*(u/√x) := by
  rw [← mul_div_assoc,le_div_iff₀ (Real.sqrt_pos.mpr hx)]
  calc
    _ ≤ u*√y*√y := by have := Real.sqrt_le_sqrt hy; gcongr
    _ = _ := by rw [mul_assoc,Real.mul_self_sqrt (hx.le.trans hy),mul_comm]

variable {H r} {ι : Type*} [DecidableEq ι] (V : ι → Finset α)
variable (l : List ι) {ν : ℝ}

def commonChannels (E : ChannelBounds H m B k p a b c A δ)
    (hr : RankOf H r) (hs : Separate V) (hp : 0 < ν)
    (hm : ∀ i, ν ≤ hMean H (V i) p) (hn : ∀ i, (V i).Nonempty) :
    ∀ j ∈ directions l, Channel (observe H r (tally V)) (axes (Option ι)) none j m p
      (δ/√ν) (20000/√ν)
  | none, h => False.elim (by simp [directions] at h)
  | some i, _ => tallyChannel V H r hr hs i (hp.trans_le (hm i))
      ((E.source _ (hn i)).trans (scale_channel hp (hm i) E.positive.le))
      ((E.target _ (hn i)).trans (scale_channel hp (hm i) (by norm_num)))

set_option maxHeartbeats 800000 in
theorem moves_coordinate_local (hRank : RankOf H r) (hLegal : ∀ x, Legal H {x})
    (P : Moves (observe H r (tally V)) (axes (Option ι)) none (directions l) m p a b c)
    (E : ChannelBounds H m B k p a b c A δ)
    (hs : Separate V) (hl : ∀ i, i ∈ l) (hn : ∀ i, (V i).Nonempty)
    (hlen : l.length ≤ S) (i : ι) (hm : ∀ j, hMean H (V i) p ≤ hMean H (V j) p)
    {g : (Option ι → ℕ) → ℝ} (hg : Bounded g 1) :
    |sample H r V (m+1) g - sample H r V (m+1)
      (replaceAt (axis (some i)) (hMean H (V i) p) g)| ≤ channelLoss S k 1 (√(hMean H (V i) p)*a) δ := by
  let x := √(hMean H (V i) p)
  have hp := h_positive H hLegal E.hp P.start.hu (hn i)
  have hx : 0 < x := Real.sqrt_pos.mpr hp
  have he : x^2 = hMean H (V i) p := Real.sq_sqrt hp.le
  have hδ := E.positive
  have hu : x*(δ/x) ≤ ((1:ℕ):ℝ)*δ := by rw [mul_div_cancel₀ _ hx.ne',Nat.cast_one,one_mul]
  have hv : x*(20000/x) ≤ ((1:ℕ):ℝ)*20000 := by
    rw [mul_div_cancel₀ _ hx.ne',Nat.cast_one,one_mul]
  have hw := local_width hx.le E.limit ((Real.sqrt_le_iff).mpr
    ⟨by positivity,E.width _ (hn i)⟩) E.hb
  have hh := scale_channels hx hlen E.hb k hδ E.limit ((E.endpoint _ (hn i)).trans E.cap)
    le_rfl hu hv E.small E.loss
  rw [he] at hh
  let ch := commonChannels V l E hRank hs hp hm hn
  have hi : some i ∈ directions l := List.mem_map.mpr ⟨i,hl i,rfl⟩
  refine le_trans (le_min ?_ ?_) hh
  · exact slice_direct P (ch _ hi) hg
  have hstep := slice_poisson P E.ha E.rankNN E.lossNN (by positivity : 0 ≤ δ/√(hMean H (V i) p))
    (by positivity : 0 ≤ 20000/√(hMean H (V i) p)) ch hi hw.1 E.hb k hw.2 hg
  simp only [directions,List.length_map] at hstep
  exact hstep


theorem moves_coordinate (hRank : RankOf H r) (hLegal : ∀ x, Legal H {x})
    (P : Moves (observe H r (tally V)) (axes (Option ι)) none (directions l) m p a b c)
    (E : ChannelBounds H m B k p a b c A δ)
    (hs : Separate V) (hl : ∀ i, i ∈ l) (hn : ∀ i, (V i).Nonempty)
    (hlen : l.length ≤ S) (i : ι) (hm : ∀ j, hMean H (V i) p ≤ hMean H (V j) p)
    {g : (Option ι → ℕ) → ℝ} (hg : Bounded g 1) :
    |sample H r V (m+1) g - sample H r V (m+1)
      (replaceAt (axis (some i)) (hMean H (V i) p) g)| ≤ unitLoss S k A δ := by
  have hS : 1 ≤ S := (List.length_pos_of_mem (hl i)).trans_le hlen
  exact (moves_coordinate_local V l hRank hLegal P E hs hl hn hlen i hm hg).trans
    (channel_mono hS (E.endpoint _ (hn i)) E.positive.le)

theorem reset_coordinate (D : ResetData H r G w v m p R d t a b c)
    (L : Links α J) (hd : Detects H L (white α)) (hr : ∀ y, row L y ≤ R)
    (E : ChannelBounds H m B k p a b c A δ)
    (hs : Separate V) (hl : ∀ i, i ∈ l) (hn : ∀ i, (V i).Nonempty)
    (hlen : l.length ≤ S) (i : ι) (hm : ∀ j, hMean H (V i) p ≤ hMean H (V j) p)
    {g : (Option ι → ℕ) → ℝ} (hg : Bounded g 1) :
    |sample H r V (m+1) g - sample H r V (m+1)
      (replaceAt (axis (some i)) (hMean H (V i) p) g)| ≤ unitLoss S k A δ :=
  moves_coordinate V l D.rank D.legal
    (resetMoves (tally V) D L hd hr (tally_display V hs l hl)) E hs hl hn hlen i hm hg

end
end Conditioning.Bridges
