import RandomGrid.Separate

/-! Uniform product estimate for the separated high-height expansion. -/
namespace RandomGrid.Scan.Params
open Finset Real
noncomputable section
open scoped Classical
variable {n : ℕ} {c : Params n} {x : Point n}
  {F A B : Finset (Point n)} {e : Edge n}

def payment (s : State n) (x : Point n) (A B : Finset (Point n)) :=
  s.Z x * (∏ i ∈ A, hit s i) * ∏ i ∈ B, s.trial i

def price (c : Params n) (A B : Finset (Point n)) := (∏ i ∈ A, c.u i) * ∏ i ∈ B, c.u i

theorem Reached.payment_nn {s : State n} (hs : c.Reached s) (x : Point n)
    (A B : Finset (Point n)) : 0 ≤ payment s x A B :=
  mul_nonneg (mul_nonneg (hs.weight_bounds x).1 (prod_nonneg fun i _ => hit_nn s i))
    (prod_nonneg fun i _ => (hs.record_nn i none).1)

theorem price_nn (c : Params n) (A B : Finset (Point n)) : 0 ≤ c.price A B :=
  mul_nonneg (prod_nonneg fun i _ => c.nonneg i) (prod_nonneg fun i _ => c.nonneg i)

theorem Tuning.sparse_cost (h : c.Tuning) (hs : c.separated F) :
    c.MaxCost F (8/logN n^3) := by
  have hp := h.log_pos
  have hl : 1 ≤ logN n := by linarith [h.large]
  intro m i hi j hj hij
  have ht : logN n^3 ≤ (ht (joinDir i j):ℝ) := by
    have hh := (hs i hi j hj hij).le
    rw [h.cut] at hh
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hh)
  have hu : lineLoad c.u (joinDir i j) i ≤ 1/logN n^3 :=
    (h.load_height _ _).trans (div_le_div_of_nonneg_left zero_le_one (by positivity) ht)
  have hv (a : ℕ) (ha : 3 ≤ a) : 1/logN n^a ≤ 1/logN n^3 :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_right₀ hl ha)
  rw [cost,limit,h.rho,h.tau,h.beta,show 8/logN n^3 = 8*(1/logN n^3) by ring]
  split <;> linarith [hv 30 (by decide),hv 12 (by decide),hv 32 (by decide),
    show 0 ≤ 1/logN n^3 by positivity]

theorem Good.moment (g : c.Good x A B) (h : c.Tuning) (hl : 200 ≤ logN n)
    (hf : ((A ∪ B).card:ℝ) ≤ 2*logN n) :
    c.expect (fun t => payment t x A B) ≤ exp 1 * c.price A B := by
  have hp := h.log_pos
  let F := ({x} : Finset (Point n)) ∪ (A ∪ B)
  have he : F = insert x (A ∪ B) := by ext; simp [F]
  have hs : c.separated F := he.symm ▸ g.spread
  have hu : (F.card:ℝ) ≤ 3*logN n := by
    rw [he,card_insert_of_not_mem g.absent,Nat.cast_add,Nat.cast_one]
    linarith
  have hh := mixed_split (F := {x}) g.disjoint (disjoint_singleton_left.mpr g.absent) (by positivity)
    (h.sparse_cost hs) (le_refl F.card)
  simp only [prod_singleton,mul_assoc] at hh
  simp only [payment,price,mul_assoc]
  refine hh.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (c.price_nn A B))
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hu 2)
    (by positivity : 0 ≤ 2*(8/logN n^3))).trans ?_
  rw [show 2*(8/logN n^3)*(3*logN n)^2 = 144/logN n by field_simp; ring,
    div_le_one hp]
  linarith

end
end RandomGrid.Scan.Params
