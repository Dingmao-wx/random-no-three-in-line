import RandomGrid.Pencil
import RandomGrid.ShortSide

/-! A short proof of the two-endpoint extension estimate. The product
of the two short parts uses injectivity. Every remaining term contains
one factor bounded by 1/H. -/
namespace RandomGrid.Scan
open Finset Real
noncomputable section

variable {n H : ℕ}

theorem split_product {a b u v t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : 0 ≤ t)
    (h₁ : a ≤ u+t) (h₂ : b ≤ v+t) :
    a*b ≤ u*v+t*(a+b) := by
  rcases le_total b t with h|h
  · linarith [mul_nonneg hu hv,mul_le_mul_of_nonneg_left h ha,mul_nonneg ht hb]
  · have hh := mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr h)
    linarith [mul_le_mul_of_nonneg_left h₂ hu,sq_nonneg t]

def extension (n H : ℕ) (B : ℝ) :=
  (B+9*H)^2 + (4*n/H)*(B+9*(logN n+1))

theorem two_side_bound (hn : 0 < n) (hH : 0 < H) (x y : Point n)
    (F G : Finset (Dir n)) {B : ℝ} (hf : (F.card:ℝ) ≤ B) (hg : (G.card:ℝ) ≤ B) :
    (∑ i ∈ outside x y, side F (joinDir x i)*side G (joinDir y i)) ≤ extension n H B := by
  let R := outside x y
  have hh := two_pencils x y _ _ (shortSide_nn F H) (shortSide_nn G H)
  have hs : (∑ i ∈ R, shortSide F H (joinDir x i)*shortSide G H (joinDir y i)) ≤
      (B+9*H)^2 := by
    have ha := (short_sum F H).trans (add_le_add_right hf (9*(H:ℝ)))
    have hb := (short_sum G H).trans (add_le_add_right hg (9*(H:ℝ)))
    have hp : 0 ≤ B := (Nat.cast_nonneg _).trans hf
    rw [sq]
    exact hh.trans (mul_le_mul ha hb (sum_nonneg (fun d _ => shortSide_nn _ _ d)) (by positivity))
  have ht (z : Point n) (T : Finset (Dir n)) (he : (T.card:ℝ) ≤ B) :
      ∑ i ∈ R, side T (joinDir z i) ≤ 2*n*(B+9*(logN n+1)) :=
    (pencil z R (side_nn T)).trans (mul_le_mul_of_nonneg_left
      ((side_sum hn T).trans (add_le_add_right he _)) (by positivity))
  have hprod (i : Point n) := split_product (side_nn F (joinDir x i)) (side_nn G (joinDir y i))
    (shortSide_nn F H (joinDir x i)) (shortSide_nn G H (joinDir y i))
    (by positivity : 0 ≤ 1/(H:ℝ)) (side_le F hH _) (side_le G hH _)
  refine (sum_le_sum (s := R) (fun i _ => hprod i)).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,extension]
  refine add_le_add hs ((mul_le_mul_of_nonneg_left (add_le_add (ht x F hf) (ht y G hg))
    (by positivity : 0 ≤ 1/(H:ℝ))).trans_eq ?_)
  ring

end
end RandomGrid.Scan
