import ResetProduct
import ScaleAlgebra

/-! Eliminate auxiliary cutoffs and bound every channel by inclusion moments.
No dependence on the locations, number or minimum mass of the regions. -/
namespace Conditioning.Bridges
open Finset Real Decouple Stein Slices
noncomputable section
open scoped Classical
variable {α : Type*} [DecidableEq α] [Fintype α] {m K J B k S : ℕ}
variable {p a b c d t R δ A : ℝ}
variable (H : Finset (Finset α)) (r : Finset α → ℕ)
variable {G : Links α K} {w v : Score α}
variable {U : List (Finset α)} {F : Finset α} {f : ℕ → List ℕ → ℝ}

omit [DecidableEq α] in
theorem exact_levels (hp : 0 ≤ p) (hu : p ≤ 1/2) (hn : 16384 ≤ center α p)
    (hm : m+1 = ⌊center α p⌋₊) :
    Central α p m ∧ Central α p (m+1) := by
  have h₁ : ((m+1:ℕ):ℝ) ≤ center α p := by rw [hm]; exact Nat.floor_le (by linarith)
  have h₂ := Nat.lt_floor_add_one (center α p)
  rw [← hm] at h₂
  have h₃ : m+1 ≤ Fintype.card α := by
    exact_mod_cast h₁.trans (show center α p ≤ (Fintype.card α:ℝ) from
      mul_le_of_le_one_right (by positivity) (by linarith))
  push_cast at h₁ h₂
  exact ⟨⟨hp,hu,hn,by linarith,by linarith,by omega⟩,
    ⟨hp,hu,hn,by push_cast; linarith,by push_cast; linarith,h₃⟩⟩

theorem below_whole (F : Finset α) (hp : 0 ≤ p) (hu : p ≤ 1) :
    hMean H F p ≤ hMean H univ p := by
  simp only [hMean,← Score.incoming_mean]
  apply avg_mono hp hu
  intro s _
  rw [free_in,all_in,number]
  exact Nat.cast_le.mpr (card_le_card inter_subset_right)

theorem balance_terms {q x y z : ℝ} (hq : 0 < q) (hy : 0 < y) (hz : 0 < z)
    (h : 4*q^2*x*y ≤ z^2) :
    ∃ d : ℝ, 0 < d ∧ q*(x*d+y/d) ≤ z := by
  refine ⟨2*q*y/z,by positivity,?_⟩
  have he : q*(y/(2*q*y/z)) = z/2 := by field_simp; ring
  rw [mul_add,he]
  have hh : q*(x*(2*q*y/z)) ≤ z/2 := by
    rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hz]
    linarith only [h]
  linarith

def witnessMoment (v : Score α) (p : ℝ) := 55296*((Fintype.card α:ℝ)*(p*secondBudget v p))

theorem eliminate_cutoff {x z : ℝ} (h' : Central α p (m+1))
    (hK : 0 < K) (hv : 0 < witnessMoment v p) (hz : 0 < z)
    (hh : 4*(rate α m * K)^2*x*witnessMoment v p ≤ z^2) :
    ∃ d : ℝ, 0 < d ∧ rate α m * resetCost v K p d x ≤ z := by
  have hm : 0 < Fintype.card α - m := Nat.sub_pos_of_lt h'.valid
  have hq : 0 < rate α m := by rw [rate]; positivity
  obtain ⟨d,hd,he⟩ := balance_terms (by positivity : 0 < rate α m * K) hv hz hh
  refine ⟨d,hd,?_⟩
  rw [mul_assoc] at he
  exact he

structure MomentTest (w v : Score α) (m K B k : ℕ) (p R D A δ : ℝ) : Prop where
  hp : 0 < p
  hu : p ≤ 1/2
  size : 16384 ≤ center α p
  level : m+1 = ⌊center α p⌋₊
  base : 0 < B
  width : center α p ≤ ((B:ℝ)^k)^2
  pos : 0 < δ
  cap : δ ≤ 1
  amp : 0 ≤ A
  limit : A ≤ 1
  round : 1+4098*p*center α p ≤ δ/2*√(center α p)
  lower : 2 ≤ D
  scale : 100000 ≤ A*√D
  mass : 0 < hMean H univ p
  gain : hMean H univ p * D ≤ w.total p
  weight : w.spread p ≤ w.total p * (δ/4096)^2
  potential : ∀ F, (freeWeight H F).spread p ≤ hMean H F p * (δ/4096)^2
  witness : 0 < witnessMoment v p
  ordinaryRank : 1024 * avg p univ (height r) ≤ ((m:ℝ)+1)*δ^2
  ordinaryLoss : ordinaryCount H m p R ≤ ((m:ℝ)+1)*(δ^2/B)
  rank : 4*(rate α m * K)^2*(1024 * avg p univ (height r))*witnessMoment v p ≤
    (gap H w p * δ^2)^2
  loss : 4*(rate α m * K)^2*(2048 * hMean H univ p)*witnessMoment v p ≤
    (gap H w p * (δ^2/B))^2

end
end Conditioning.Bridges
