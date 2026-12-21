import RandomGrid.ScanEntropy
import RandomGrid.LoadSum

/-! Joint success bound with the mass of the individual joining
line retained. A uniform worst-line bound would lose the variance rate. -/
namespace RandomGrid.Scan.Params
open Real Finset
noncomputable section
open scoped Classical
variable {n : ℕ} {c : Params n} {x y : Point n}

theorem double_hit (c : Params n) (he : x ≠ y) :
    c.expect (fun t => hit t x*hit t y) ≤
      exp (2*c.chargeBound (lineLoad c.u (joinDir x y) x)*2^2)*(c.u x*c.u y) := by
  let A := lineLoad c.u (joinDir x y) x
  have hh : c.MaxCost (∅ ∪ ({x,y} ∪ ∅)) (c.chargeBound A) := by
    apply c.cost_bound
    intro i hi j hj hne
    simp only [empty_union,union_empty,mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
    · contradiction
    · exact le_rfl
    · unfold A
      rw [join_symm, lineLoad_eq (joined _ _).symm]
    · contradiction
  have hh' := mixed_split (A := {x,y}) (B := ∅) (F := ∅) (l := 2)
    (by simp) (by simp) (c.charge_nn (load_nn c.nonneg _ _)) hh
    (by simp [he,he.symm])
  simpa only [prod_empty,prod_pair he,Nat.cast_ofNat,one_mul,mul_one] using hh'

def varianceConst := 16*exp 32
def noise (c : Params n) := c.ρ+c.τ+c.β

theorem varianceConst_pos : 0 < varianceConst := by unfold varianceConst; positivity

theorem noise_nn (c : Params n) : 0 ≤ c.noise :=
  add_nonneg (add_nonneg (c.beta.1.trans c.rho) c.tau) c.beta.1

theorem Tuning.linearize (h : c.Tuning) (d : Dir n) (x : Point n) :
    exp (2*c.chargeBound (lineLoad c.u d x)*2^2) ≤
      1+varianceConst*(c.noise+lineLoad c.u d x) := by
  let V := 2*c.chargeBound (lineLoad c.u d x)*2^2
  have hv : 0 ≤ V := by
    have := c.charge_nn (load_nn c.nonneg d x)
    unfold V
    positivity
  have hu : V ≤ 32 := by
    unfold V chargeBound
    linarith [h.rho_le,c.load d x,c.beta.2]
  have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (-V)) (exp_pos V).le
  rw [← exp_add,neg_add_cancel,exp_zero] at hh
  have hh' := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hu) hv
  have he : varianceConst*(c.noise+lineLoad c.u d x) = V * exp 32 := by
    unfold varianceConst noise V chargeBound
    ring
  rw [he]
  change exp V ≤ _
  linarith

theorem Tuning.pair_upper (h : c.Tuning) (x y : Point n) :
    c.expect (fun t => hit t x*hit t y) ≤ (if x = y then c.u x else 0) +
      c.u x*((1+varianceConst*c.noise)*c.u y+
        varianceConst*(lineLoad c.u (joinDir x y) x*c.u y)) := by
  by_cases he : x = y
  · subst y
    have hr (t : State n) : hit t x * hit t x = hit t x := by unfold hit; split <;> simp
    simp only [hr,if_pos rfl]
    have ha := c.nonneg x
    have hb := load_nn c.nonneg (joinDir x x) x
    have hc := varianceConst_pos
    have hd := c.noise_nn
    exact (c.hit_upper x).trans (le_add_of_nonneg_right (by positivity))
  rw [if_neg he,zero_add]
  exact (c.double_hit he).trans ((mul_le_mul_of_nonneg_right
    (h.linearize (joinDir x y) x) (mul_nonneg (c.nonneg x) (c.nonneg y))).trans_eq (by ring))

end
end RandomGrid.Scan.Params
