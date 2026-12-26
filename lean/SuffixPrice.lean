import RegionOrder
import ScaledPrice

/-! Charge each suffix at the scale of its smallest remaining mean. -/
namespace Conditioning.Bridges
open Finset Real Decouple Stein Slices Square RandomGrid
noncomputable section
open scoped Classical
variable {n K m : ℕ} {p : ℝ}
variable {c C d a b : ℝ} {U : Regions n} {R : Finset (Point n)}
variable {f : ℕ → List ℕ → ℝ}
variable {s S k B : ℕ} {δ A : ℝ}

def widths (p δ : ℝ) (R : Finset (Point n)) := localWidth δ (√(regionMean R p))

theorem widths_spec (hp : 0 ≤ p) (hu : p ≤ 1) (h1 : δ ≤ 1)
    (h : (n:ℝ)^2*p ≤ ((B:ℝ)^k)^2) (hB : 0 < B) (R : Finset (Point n)) :
    0 < widths p δ R ∧ widths p δ R ≤ B^k :=
  local_width (Real.sqrt_nonneg _) h1
    ((Real.sqrt_le_sqrt ((region_ceiling R hp hu).trans h)).trans_eq
      (Real.sqrt_sq (by positivity))) hB

theorem suffix_cost (L : Score (Point n) → ℕ → ℝ → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hl : U.length ≤ S) (hr : 0 < regionMean R p)
    (ho : ∀ T ∈ U, regionMean R p ≤ regionMean T p)
    (hc : ∀ T ∈ U, L (freeWeight (triples n) T) m p ≤ D*√(regionMean T p)) :
    √(regionMean R p) * regionPrice (triples n) U.get (List.finRange U.length) m p L ≤
      S*D := by
  let I := (List.finRange U.length).toFinset
  have hi : I.card ≤ S := (List.toFinset_card_le _).trans (by simpa using hl)
  rw [regionPrice,mul_sum]
  refine le_trans (b := ∑ _i ∈ I, D) (sum_le_sum ?_) ?_
  · intro i _
    have ht := U.get_mem i
    have hle := ho _ ht
    have hpos := hr.trans_le hle
    rw [free_total,mul_max_of_nonneg _ _ (Real.sqrt_nonneg _),mul_zero]
    refine max_le hD ?_
    rw [← mul_div_assoc,div_le_iff₀ hpos]
    calc
      _ ≤ √(regionMean (U.get i) p) * (D*√(regionMean (U.get i) p)) :=
        mul_le_mul_of_nonneg_left (hc _ ht) (Real.sqrt_nonneg _) |>.trans
          (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hle) (by positivity))
      _ = _ := by rw [mul_left_comm,Real.mul_self_sqrt hpos.le]
  · rw [sum_const,nsmul_eq_mul]
    gcongr

structure Scaled (n K m B : ℕ) (p a b A δ : ℝ) : Prop where
  endpoint : ∀ T : Finset (Point n), T.Nonempty →
    √(regionMean T p)*endpointPrice (triples n) (longScore (K^2) n) m p ≤ A
  rank : rankPrice (triples n) M (longScore (K^2) n) (K^2) m p a ≤ δ^2
  isolate : isolatePrice (triples n) (longScore (K^2) n) (K^2) m p (rowBound n) b * B ≤ δ^2
  src : ∀ T : Finset (Point n), T.Nonempty →
    sourceCost (freeWeight (triples n) T) m p ≤ δ*√(regionMean T p)
  tgt : ∀ T : Finset (Point n), T.Nonempty →
    targetCost (freeWeight (triples n) T) m p ≤ 20000*√(regionMean T p)

theorem head_scaled (hp : 0 < p) (hu : p ≤ 1/2) (hB : 0 < B) (k : ℕ)
    (hδ : 0 < δ) (h1 : δ ≤ 1) (hA : A ≤ 1)
    (h : Scaled n K m B p a b A δ) (hl : (R::U).length ≤ S)
    (ho : increasing p (R::U)) (hne : ∀ T ∈ R::U, T.Nonempty) :
    headPrice R U m K (widths p δ R) B k p a b ≤ unitLoss S k A δ := by
  have hr := hne R (by simp)
  have hμ := region_positive hr hp hu
  have hh : ∀ T ∈ R::U, regionMean R p ≤ regionMean T p := by
    intro T ht
    rcases List.mem_cons.mp ht with rfl|ht
    · exact le_rfl
    exact (List.pairwise_cons.mp ho).1 _ ht
  have hs := suffix_cost sourceCost hδ.le hl hμ hh (fun T hT => h.src T (hne T hT))
  have ht := suffix_cost targetCost (by norm_num : (0:ℝ) ≤ 20000) hl hμ hh
    (fun T hT => h.tgt T (hne T hT))
  have hx := scale_price (Real.sqrt_pos.mpr hμ) hl hB k hδ h1 hA
    (h.endpoint R hr) hs ht h.rank h.isolate
  rw [Real.sq_sqrt hμ.le] at hx
  simp only [headPrice,price,List.length_finRange,widths]
  exact hx

theorem sum_scaled (hp : 0 < p) (hu : p ≤ 1/2) (hB : 0 < B) (k : ℕ)
    (hδ : 0 < δ) (h1 : δ ≤ 1) (hA : A ≤ 1)
    (h : Scaled n K m B p a b A δ) (hl : U.length ≤ S)
    (ho : increasing p U) (hne : ∀ T ∈ U, T.Nonempty) :
    sumPrice m K B k p a b (widths p δ) U ≤ U.length * unitLoss S k A δ := by
  induction U with
  | nil => simp [sumPrice]
  | cons R T ih =>
    have hx := head_scaled hp hu hB k hδ h1 hA h hl ho hne
    have hy := ih (le_trans (by simp) hl) (List.pairwise_cons.mp ho).2
      (fun Y hY => hne Y (List.mem_cons_of_mem R hY))
    rw [sumPrice,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact add_le_add hy hx

end
end Conditioning.Bridges
