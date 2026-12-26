import GridCutoff
import OrderedOptimum

/-! A uniform estimate depending only on global quantities, never on individual regions. -/
namespace Conditioning.Bridges
open Filter Topology
open Finset Real Decouple Stein Slices Square RandomGrid
noncomputable section
open scoped Classical
variable {n K m : ℕ} {p : ℝ}
variable {c C d a b : ℝ} {U : Regions n} {R : Finset (Point n)}
variable {f : ℕ → List ℕ → ℝ}
variable {s S k B : ℕ} {δ A : ℝ}
variable {Y X : ℝ}

structure Budget (K : ℕ) (c C A δ X Y : ℝ) : Prop where
  hk : 0 < K
  hd : 2 ≤ liftFloor K c C
  hl : 1 ≤ δ*liftFloor K c C
  amp : 100000 ≤ A*√(liftFloor K c C)
  hA : 0 ≤ A
  uA : A ≤ 1
  pos : 0 < δ
  cap : δ ≤ 1
  x : 0 < X
  y : 0 < Y
  ord : X*(1+497664*C^2) ≤ δ^2*(c/2)
  aux : 4*C*((K^2:ℕ):ℝ)*(X*Y+82944*C/Y) ≤ δ^2

structure Global (n K B k : ℕ) (c C d δ X : ℝ) : Prop where
  hn : 0 < n
  hnk : K ≤ n
  hu : d/n ≤ 1/2
  size : 16384 ≤ d*n
  round : 1+4098*d^2 ≤ δ/2*√(d*n)
  release : releaseRate (K^2) n c C ≤ (δ/4096)^2
  potential : d/n+varRate n c C ≤ (δ/4096)^2
  hB : 0 < B
  width : d*n ≤ ((B:ℝ)^k)^2
  logs : log (n:ℝ)+1 ≤ B
  rare : 2048 * allMean n (d/n) * (B:ℝ)^2 ≤ n*X
  rank : 1024 * avg (d/n) univ (height (M (n := n))) ≤ n*X

theorem center_exact (hn : 0 < n) (d : ℝ) : center (Point n) (d/n) = d*n := by
  rw [grid_center]; field_simp; ring

theorem scale_global (hc : 0 < c) (hd : c ≤ d) (hC : d ≤ C)
    (h : Budget K c C A δ X Y) (g : Global n K B k c C d δ X)
    (hm : m+1 = ⌊d*n⌋₊) (ht : δ ≤ allMean n (d/n)) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ Scaled n K m B (d/n) a b A δ := by
  have hn := g.hn
  have hd' := hc.trans_le hd
  have hp : 0 < d/n := by positivity
  have hu : d/n ≤ 1 := by linarith [g.hu]
  have hμ := h.pos.trans_le ht
  have hh : 2*allMean n (d/n) ≤ (longScore (K^2) n).total (d/n) := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left h.hd hμ.le).trans (total_lift K h.hk g.hnk hc hd hC g.hu)
  have hL : 1 ≤ (longScore (K^2) n).total (d/n) :=
    h.hl.trans ((mul_le_mul_of_nonneg_right ht (by linarith [h.hd])).trans
      (total_lift K h.hk g.hnk hc hd hC g.hu))
  have hv := (release_variance (K^2) hn hc hd hC g.hu).trans
    (mul_le_mul_of_nonneg_left g.release (by linarith : 0 ≤ (longScore (K^2) n).total (d/n)))
  have hm' : m+1 = ⌊center (Point n) (d/n)⌋₊ := by rwa [center_exact hn]
  have he : 1+4098*(d/n)*center (Point n) (d/n) ≤ δ/2*√(center (Point n) (d/n)) := by
    rw [center_exact hn,show 4098*(d/n)*(d*n) = 4098*d^2 by field_simp; ring]
    exact g.round
  have hi := score_scale (longScore (K^2) n) hp g.hu hm' (by rw [center_exact hn]; positivity)
    h.pos h.cap he hv
  have hj (R : Finset (Point n)) := score_scale (freeWeight (triples n) R) hp g.hu hm'
    (by rw [center_exact hn]; positivity) h.pos h.cap he (by
      rw [free_spread,free_total]
      exact (potential_uniform R hn hc hd hC g.hu).trans
        (mul_le_mul_of_nonneg_left g.potential (by rw [← free_total]; exact total_pos _ hp.le hu)))
  have ho : (n:ℝ)*X*(1+497664*C^2) ≤ δ^2*(m+1:ℝ) := by
    have hf := Nat.lt_floor_add_one (d*(n:ℝ))
    rw [← hm] at hf
    push_cast at hf
    have hcut : n*(c/2) ≤ (m:ℝ)+1 := by
      linarith only [hf,g.size,mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) n)]
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left h.ord (Nat.cast_nonneg _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hcut (sq_nonneg _)
  obtain ⟨a,b,ha,hb,hr,hz⟩ := grid_cutoffs hn hd' hC hμ.le (zero_lt_one.trans_le hL) hh
    (second_scaled _ hL hv h.pos h.cap) (rate_round hp g.hu hm').1 g.hB g.logs
    h.x.le h.y g.rare g.rank ho h.aux
  refine ⟨a,b,ha,hb,?_,hr,hz,?_,?_⟩
  · intro R _
    have hw := link_bound hi (hj univ) h.cap (by
      rw [free_total]; change allMean n (d/n) ≤ _; linarith)
    rw [endpointPrice,gap,free_total]
    exact amplify_bound hμ (below_all R hp g.hu) h.hd (total_lift K h.hk g.hnk hc hd hC g.hu)
      h.hA h.amp hw
  · intro R _
    simpa only [free_total] using (hj R).1
  · intro R _
    simpa only [free_total] using (hj R).2

def envelope (S k : ℕ) (A δ e : ℝ) :=
  max (4098*δ + S*|e|) (S * unitLoss S k A δ)

theorem global_optimum (hc : 0 < c) (hd : c ≤ d) (hC : d ≤ C)
    (h : Budget K c C A δ X Y) (g : Global n K B k c C d δ X)
    (hs : U.Pairwise Disjoint) (hlen : U.length ≤ S) :
    fixedTV d U ≤ envelope S k A δ (steinRate n c C) := by
  have hm : 1 ≤ ⌊d*n⌋₊ := Nat.le_floor (by push_cast; linarith [g.size])
  have hj := Nat.sub_add_cancel hm
  have hl : 1 < liftFloor K c C := by linarith [h.hd]
  rcases le_total δ (allMean n (d/n)) with ht|ht
  · obtain ⟨a,b,ha,hb,hp⟩ := scale_global hc hd hC h g hj ht
    exact (ordered_optimum g.hn h.hk g.hnk hc hd hC g.hu hl g.size hs ha hb g.hB g.width
      h.pos h.cap h.uA h.hA hp hlen).trans (le_max_right ..)
  have hn := g.hn
  have hd' := hc.trans_le hd
  have hx := fixed_optimum hn h.hk g.hnk hc hd hC g.hu hl g.size hs
    one_pos one_pos (by decide : 0 < (1:ℕ)) 0 (fun _ => 1) (by simp)
  refine (hx.trans (min_le_left ..)).trans (le_max_of_le_left ?_)
  unfold sparseCost
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left ((below_all _ (by positivity) g.hu).trans ht) (by norm_num)
  · exact (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) (abs_nonneg _))

end
end Conditioning.Bridges
