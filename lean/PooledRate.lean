import NormalizedLoad

/-! A quantitative comparison for growing lists, with variable ladder depth. -/
namespace Conditioning.Bridges
open Filter Topology Finset Real Decouple Stein Slices
noncomputable section
open scoped Classical
variable {α : Type*} [DecidableEq α] [Fintype α] {m B k S : ℕ}
variable {p a b c δ A : ℝ}
variable {H : Finset (Finset α)} {r : Finset α → ℕ} {w : Score α}
variable {U : List (Finset α)} {F : Finset α} {f : ℕ → List ℕ → ℝ}

variable {C e D W : ℝ} {q : ℕ}

def ladderSize (S k : ℕ) := (9*((S:ℝ)+1))^k
def listTerm (S k : ℕ) (C e : ℝ) := ladderSize S k * ((S:ℝ)+1) * C * e
def pooledRate (S k : ℕ) (C e D : ℝ) :=
  204800000 * listTerm S k C e + 600000 * √((S:ℝ)/D)

theorem ladder_one (S k : ℕ) : 1 ≤ ladderSize S k :=
  one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) S])

theorem factor_size (S k : ℕ) : ((S:ℝ)+1)*factor S k ≤ ladderSize S k := by
  induction k with
  | zero => simp [factor,ladderSize]
  | succ k ih =>
    have hh := ladder_one S k
    have hs := Nat.cast_nonneg (α := ℝ) S
    have hn : 0 ≤ ladderSize S k := by linarith
    rw [factor,show ladderSize S (k+1) = ladderSize S k*(9*((S:ℝ)+1)) by
      simp [ladderSize,pow_succ]]
    linarith only [mul_le_mul_of_nonneg_left ih hs,
      mul_le_mul_of_nonneg_left hh (show 0 ≤ (S:ℝ)+1 by positivity),hn]

theorem size_lower (hk : 0 < k) : (S:ℝ)+1 ≤ ladderSize S k := by
  have hs := Nat.cast_nonneg (α := ℝ) S
  exact (show (S:ℝ)+1 ≤ 9*((S:ℝ)+1) by linarith).trans
    (le_self_pow₀ (by linarith) hk.ne')

theorem local_price (hk : 0 < k) (hd : 0 ≤ δ) :
    localCost S k δ ≤ 50000 * ladderSize S k * δ := by
  have hs := Nat.cast_nonneg (α := ℝ) S
  have ha := mul_le_mul_of_nonneg_right (factor_size S k) hd
  have hb := mul_le_mul_of_nonneg_right (size_lower (S := S) hk) hd
  have hc := mul_le_mul_of_nonneg_right (ladder_one S k) hd
  unfold localCost channelLoss
  push_cast
  linarith only [ha,hb,hc,hd]

theorem pooled_rate (hk : 0 < k) (hC : 1 ≤ C) (he : 0 < e) :
    pooledCost S k (loadScale C e) (rankScale D) ≤ pooledRate S k C e D := by
  have hc : 0 < C := by linarith
  unfold pooledCost pooledRate
  apply add_le_add
  · have hd : 0 ≤ loadScale C e := by unfold loadScale; positivity
    calc
      _ ≤ ((S:ℝ)+1)*(50000*ladderSize S k*loadScale C e) :=
        mul_le_mul (by linarith) (local_price hk hd) (localCost_nn hd) (by positivity)
      _ = _ := by unfold listTerm loadScale; ring
  · rw [Real.sqrt_div (Nat.cast_nonneg _)]
    unfold rankScale
    exact le_of_eq (by ring)

theorem scale_le_list (k : ℕ) (hC : 1 ≤ C) (he : 0 < e) :
    loadScale C e ≤ 4096 * listTerm S k C e := by
  have hc : 0 < C := by linarith
  have h : 1 ≤ ladderSize S k * ((S:ℝ)+1) :=
    one_le_mul_of_one_le_of_one_le (ladder_one S k) (by simp)
  unfold loadScale listTerm
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ C*e by positivity)]

theorem normalized_conditional (h : NormalizedLoad H r w m B k p W D C e)
    (hk : 0 < k) (hd : loadScale C e ≤ 1) (hD : 100000^2 ≤ D)
    (hr : RankOf H r) (hl : ∀ x, Legal H {x}) (hw : ExtendsFree H w)
    (hs : U.Pairwise Disjoint) (hlen : U.length ≤ S) :
    hDistance H r p (m+1) U ≤ pooledRate S k C e D := by
  obtain ⟨P,E⟩ := load_family (normalized_test h hd hD) hr hl hw
  exact (pooled_conditional P E hs hlen).trans (pooled_rate hk h.constant h.pos)

def residueError (H : Finset (Finset α)) (r : Finset α → ℕ)
    (p : ℝ) (m q : ℕ) (U : List (Finset α)) (f : ℕ → List ℕ → ℝ) :=
  |slice univ m (fun s => f (r s%q) (hCounts H U s)) -
    (∑ j ∈ range q, hProduct H p U (f j))/q|

theorem normalized_residue (h : NormalizedLoad H r w m B k p W D C e)
    (hk : 0 < k) (hd : loadScale C e ≤ 1) (hD : 100000^2 ≤ D)
    (hr : RankOf H r) (hl : ∀ x, Legal H {x}) (hw : ExtendsFree H w) (hq : 0 < q)
    (hs : U.Pairwise Disjoint) (hlen : U.length ≤ S) (hf : ∀ i t, |f i t| ≤ 1) :
    residueError H r p (m+1) q U f ≤ pooledRate S k C e D +
      (100000*((q:ℝ)/√(D*hMean H univ p)) + 16384 * listTerm S k C e) := by
  obtain ⟨P,E⟩ := load_family (normalized_test h hd hD) hr hl hw
  have hh := pooled_joint P E hs hlen (f := fun i t => f (i%q) t) (fun _ _ => hf _ _)
  have hv := rank_uniform_mod P E.ha hq (g := fun j => hProduct H p U (f j))
    (fun j => product_unit H U E.hp.le (by linarith [P.upper]) (hf j))
  unfold residueError
  refine (abs_sub_le _ _ _).trans ((add_le_add hh hv).trans
    (add_le_add (pooled_rate hk h.constant h.pos) (add_le_add ?_ ?_)))
  · obtain ⟨L⟩ := P.family [] (by simp)
    have hn : (univ : Finset α).Nonempty := card_pos.mp (by
      rw [card_univ]
      exact (Nat.succ_pos m).trans_le L.finish.valid)
    have hμ := Real.sqrt_pos.mpr h.mass
    have hb := (le_div_iff₀' hμ).mpr (E.endpoint univ hn)
    refine (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg q)).trans_eq ?_
    rw [Real.sqrt_mul (by linarith : 0 ≤ D)]
    unfold rankScale
    ring
  · have h1 : loadScale C e ^ 2 ≤ loadScale C e := by nlinarith [E.positive]
    linarith only [h1,scale_le_list (S := S) k h.constant h.pos]

end
end Conditioning.Bridges
