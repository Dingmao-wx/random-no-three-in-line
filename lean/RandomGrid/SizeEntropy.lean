import RandomGrid.SizeCode

/-! The fixed-layer entropy bound uses only the expected output
size and the probability of producing fewer than k sites. -/
namespace RandomGrid.Scan
open Real Finset Tagged
noncomputable section

theorem point_code {p : ℝ} (hp : 0 ≤ p) (L : ℝ) :
    entropyTerm p ≤ p*(L-1) + exp (-L) := by
  rcases hp.eq_or_lt with he|he
  · simp [← he,entropyTerm,(exp_pos _).le]
  have hh := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos (exp_pos (-L)) he)) hp
  rw [log_div (exp_pos _).ne' he.ne',log_exp,mul_sub p (exp _ / p),mul_div_cancel₀ _ he.ne'] at hh
  unfold entropyTerm
  linarith

variable {n k : ℕ} {S : Finset (Point n)}

structure Law (S : Finset (Point n)) where
  p : Finset (Point n) → ℝ
  nn : ∀ X ∈ outputs S, 0 ≤ p X
  total : ∑ X ∈ outputs S, p X = 1

namespace Law
variable (P : Law S)

def entropy := ∑ X ∈ outputs S, entropyTerm (P.p X)
def mean := ∑ X ∈ outputs S, P.p X * X.card
def miss (k : ℕ) := ∑ X ∈ outputs S, if X.card < k then P.p X else 0

theorem hit (hm : P.miss k < 1) : 0 < Z S k := by
  by_contra! h
  have hh (X : Finset (Point n)) (hx : X ∈ outputs S) : X.card < k := by
    by_contra! hk
    obtain ⟨Y,hy,hk'⟩ := exists_subset_card_eq hk
    obtain ⟨hs,hl⟩ := mem_outputs.mp hx
    have ht : Y ∈ layer S k := mem_layer.mpr ⟨⟨hy.trans hs,hk'⟩,hl.subset hy⟩
    exact (not_lt.mpr h) (card_pos.mpr ⟨Y,ht⟩)
  have he : P.miss k = 1 := (sum_congr rfl (fun X hx => if_pos (hh X hx))).trans P.total
  linarith

theorem extras (k : ℕ) :
    ∑ X ∈ outputs S, P.p X * (extra k X.card:ℝ) = P.mean-k+P.miss k*k := by
  simp only [extra_real,mul_add,mul_sub,mul_ite,mul_zero,sum_add_distrib,sum_sub_distrib,
    ← sum_mul,P.total,one_mul,mean,miss]
  simp only [sum_mul,ite_mul,zero_mul]

theorem entropy_bound (hp : 0 < S.card) (hm : P.miss k < 1) :
    P.entropy ≤ log (Z S k:ℝ) + log ((S.card:ℝ)+1) +
      (P.mean-k+P.miss k*k)*log (S.card:ℝ) := by
  have hh := sum_le_sum (s := outputs S)
    (fun X hx => point_code (P.nn X hx) (code S k X.card))
  rw [sum_add_distrib] at hh
  refine (hh.trans (add_le_add le_rfl (kraft S hp (P.hit hm)))).trans ?_
  rw [← P.extras]
  simp only [code,mul_add,mul_sub,← mul_assoc,mul_one,sum_add_distrib,sum_sub_distrib,
    ← sum_mul,P.total,one_mul]
  linarith

end Law
end
end RandomGrid.Scan
