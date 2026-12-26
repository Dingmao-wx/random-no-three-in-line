import DepthDecay

/-! Summing over corners and then over scaled depths. -/
namespace Conditioning.Square
open Finset Real Filter Topology RandomGrid
noncomputable section
open scoped Classical

variable {n : ℕ} {t T c d C w : ℝ}

def shortEnd (t : ℝ) (j : Fin n) : ℝ :=
  if 0 < j.val ∧ (j.val:ℝ)*t^2 < n then 1 else 0

theorem short_nonneg (t : ℝ) (j : Fin n) : 0 ≤ shortEnd t j := by
  unfold shortEnd
  split <;> norm_num

theorem short_sum (ht : 0 < t) (n : ℕ) :
    (∑ j : Fin n, shortEnd t j) ≤ (n:ℝ)/t^2 := by
  let S := univ.filter fun j : Fin n => 0 < j.val ∧ (j.val:ℝ)*t^2 < n
  have h : S.card ≤ (Icc 1 ⌊(n:ℝ)/t^2⌋₊).card := by
    apply card_le_card_of_injOn Fin.val _ (Fin.val_injective.injOn)
    intro j hj
    obtain ⟨hp,hj'⟩ := (mem_filter.mp hj).2
    exact mem_Icc.mpr ⟨hp,Nat.le_floor ((le_div_iff₀ (by positivity)).mpr hj'.le)⟩
  rw [Nat.card_Icc,add_tsub_cancel_right] at h
  unfold shortEnd
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))

theorem short_pair_sum (ht : 0 < t) (n : ℕ) :
    (∑ j : Fin n, (shortEnd t j + shortEnd t j.rev)) ≤ 2*((n:ℝ)/t^2) := by
  have hr : (∑ j : Fin n, shortEnd t j.rev) = ∑ j : Fin n, shortEnd t j :=
    Fintype.sum_equiv Fin.revPerm _ _ (fun _ => rfl)
  rw [sum_add_distrib,hr,two_mul]
  exact add_le_add (short_sum ht n) (short_sum ht n)

def tailPiece (T d : ℝ) (x : Point n) :=
  if nearLeft x ∧ T ≤ depthScale n x.1.val then |siteScale d x| else 0

theorem piece_nonneg (T d : ℝ) (x : Point n) : 0 ≤ tailPiece T d x := by
  unfold tailPiece
  split <;> positivity

theorem short_cover {x : Point n} (hx : nearLeft x) (ha : 0 < x.1.val)
    (hb : (along x:ℝ)*t^2 < n) : 1 ≤ shortEnd t x.2 + shortEnd t x.2.rev := by
  have hr : x.2.rev.val = otherSide x.2 := by rw [Fin.val_rev,otherSide]; omega
  rcases le_total x.2.val (otherSide x.2) with h|h
  · rw [along,min_eq_left h] at hb
    have he : shortEnd t x.2 = 1 := if_pos ⟨ha.trans_le hx.2.1,hb⟩
    rw [he]
    exact le_add_of_nonneg_right (short_nonneg ..)
  · rw [along,min_eq_right h] at hb
    have he : shortEnd t x.2.rev = 1 := by
      unfold shortEnd
      rw [hr,if_pos ⟨ha.trans_le hx.2.2,hb⟩]
    rw [he]
    exact le_add_of_nonneg_left (short_nonneg ..)

theorem piece_bound (hg : DeepGrid n) (x : Point n) (ht : 1 ≤ depthScale n x.1.val)
    (hc : 0 < c) (hd : c ≤ d) (hC : d ≤ C) (hu : d/n ≤ 1/2) (T : ℝ) :
    tailPiece T d x ≤ scaleBound C * decayCost c / (depthScale n x.1.val)^2 +
      scaleBound C * (shortEnd (depthScale n x.1.val) x.2 +
        shortEnd (depthScale n x.1.val) x.2.rev) := by
  have hs : 0 < scaleBound C := Real.exp_pos _
  have hcost : 0 ≤ decayCost c := by unfold decayCost; positivity
  have hp := add_nonneg (short_nonneg (depthScale n x.1.val) x.2)
    (short_nonneg (depthScale n x.1.val) x.2.rev)
  unfold tailPiece
  split
  · rename_i hh
    rcases le_or_gt (n:ℝ) (along x * (depthScale n x.1.val)^2) with hb|hb
    · have h := regular_decay hg hh.1 ht hb hc hd hC hu
      have hz : 0 < depthScale n x.1.val := by linarith
      exact ((le_div_iff₀ (by positivity)).mpr h).trans (le_add_of_nonneg_right (by positivity))
    · have h := short_cover hh.1 (depth_positive ht) hb
      have he := siteScale_bound x (hc.le.trans hd) hC hu
      have he' : |siteScale d x| ≤ scaleBound C := he.trans
        (mul_le_of_le_one_right hs.le (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))))
      exact (he'.trans (le_mul_of_one_le_right hs.le h)).trans (le_add_of_nonneg_left (by positivity))
  · positivity

def rowCost (c C : ℝ) := scaleBound C * (decayCost c + 2)

theorem rowCost_pos (c C : ℝ) : 0 < rowCost c C := by
  unfold rowCost scaleBound decayCost
  positivity

theorem row_bound (hg : DeepGrid n) (a : Fin n) (hT : 1 ≤ T)
    (hc : 0 < c) (hd : c ≤ d) (hC : d ≤ C) (hu : d/n ≤ 1/2) :
    (∑ b : Fin n, tailPiece T d (a,b)) ≤
      (n:ℝ)*rowCost c C * (if T ≤ depthScale n a.val then 1/(depthScale n a.val)^2 else 0) := by
  split
  · rename_i ht
    refine (sum_le_sum (fun b _ => piece_bound hg (a,b) (hT.trans ht) hc hd hC hu T)).trans ?_
    dsimp only
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,← mul_sum]
    have h := mul_le_mul_of_nonneg_left (short_pair_sum (zero_lt_one.trans_le (hT.trans ht)) n)
      (show 0 ≤ scaleBound C from (Real.exp_pos _).le)
    refine (add_le_add le_rfl h).trans_eq ?_
    unfold rowCost
    ring
  · rename_i ht
    simp [tailPiece,ht]

theorem depth_step (hT : 1 ≤ T) (hw : 0 < w) (hu : w ≤ 1) (ht : 0 ≤ t) :
    w * (if T ≤ t then 1/t^2 else 0) ≤
      6 * (1/(T+t) - 1/(T+t+w)) := by
  have hp := zero_lt_one.trans_le hT
  split
  · rename_i h
    have ht' := hp.trans_le h
    have he : (T+t)*(T+t+w) ≤ 6*t^2 := by
      have hh := mul_le_mul (show T+t ≤ 2*t by linarith) (show T+t+w ≤ 3*t by linarith)
        (by positivity) (by positivity)
      linarith
    rw [div_sub_div _ _ (by positivity) (by positivity),
      show 1*(T+t+w) - (T+t)*1 = w by ring,mul_one_div,← mul_div_assoc,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_left he hw.le]
  · rw [mul_zero]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr
      (one_div_le_one_div_of_le (by positivity) (by linarith)))

theorem depth_sum (hT : 1 ≤ T) (hw : 0 < w) (hu : w ≤ 1) (n : ℕ) :
    w * (∑ a : Fin n, if T ≤ (a.val:ℝ)*w then 1/((a.val:ℝ)*w)^2 else 0) ≤ 6/T := by
  have hp := zero_lt_one.trans_le hT
  let f := fun j : ℕ => 1/(T+(j:ℝ)*w)
  rw [Fin.sum_univ_eq_sum_range (fun j => if T ≤ (j:ℝ)*w then 1/((j:ℝ)*w)^2 else 0),mul_sum]
  calc
    _ ≤ ∑ a ∈ range n, 6 * (f a - f (a+1)) := by
      apply sum_le_sum
      intro a _
      simp only [f,Nat.cast_add,Nat.cast_one,add_mul,one_mul,← add_assoc]
      exact depth_step hT hw hu (by positivity)
    _ ≤ _ := by
      rw [← mul_sum,sum_range_sub']
      have hf : 0 ≤ f n := by unfold f; positivity
      rw [show f 0 = 1/T by simp [f],show 6/T = 6 * (1/T) by ring]
      linarith

theorem side_sum (hg : DeepGrid n) (hw : normalStep n ≤ 1) (hT : 1 ≤ T)
    (hc : 0 < c) (hd : c ≤ d) (hC : d ≤ C) (hu : d/n ≤ 1/2) :
    normalStep n * (∑ x : Point n, tailPiece T d x) ≤ (n:ℝ)*rowCost c C * (6/T) := by
  have hn : 0 < n := by linarith [hg.size]
  have hw' : 0 < normalStep n := div_pos hg.width (by positivity)
  rw [Fintype.sum_prod_type]
  refine (mul_le_mul_of_nonneg_left
    (sum_le_sum (fun a _ => row_bound hg a hT hc hd hC hu)) hw'.le).trans ?_
  rw [← mul_sum,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) (rowCost_pos ..).le)
  simpa only [depthScale,normalStep,mul_div_assoc] using depth_sum hT hw' hw n

end
end Conditioning.Square
