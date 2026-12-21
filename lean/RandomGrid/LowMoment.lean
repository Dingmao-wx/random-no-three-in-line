import RandomGrid.LowRisk
import RandomGrid.TiltedPower

/-! The 24th moment of the short-direction sum under the tilt.
A repeated success incurs at most the cap two. -/
namespace RandomGrid.Scan.Params
open Real Finset
noncomputable section
open scoped Classical
variable {n : ℕ} {c : Params n} {x : Point n}

def lowConst := exp (2*4*(25:ℝ)^2)

theorem Tuning.tilt_success (h : c.Tuning) (A : Finset (Point n)) (hx : x ∉ A)
    (ha : A.card ≤ 24) :
    c.expect (fun t => t.Z x * ∏ j ∈ A, hit t j) ≤ lowConst*(∏ j ∈ A, c.u j) := by
  have hc : c.MaxCost ({x} ∪ (A ∪ ∅)) 4 :=
    fun m i _ j _ _ => c.cost_le h.rho_le m i j
  have hh := mixed_split (F := {x}) (A := A) (B := ∅) (l := 25) (by simp)
    (by simp [hx]) (by norm_num) hc (by simp [hx]; omega)
  simpa only [lowConst,prod_empty,prod_singleton,mul_one,Nat.cast_ofNat] using hh

theorem Tuning.tilt_weighted (h : c.Tuning) (x : Point n)
    (A : Finset (Point n)) (hs : A ⊆ nearSites x) (ha : A.card ≤ 24) :
    c.expect (fun t => t.Z x * ∏ j ∈ A, (c.limit (joinDir x j) x * hit t j)) ≤
      lowConst*(∏ j ∈ A, (c.limit (joinDir x j) x * c.u j)) := by
  have hx : x ∉ A := fun he => (mem_filter.mp (hs he)).2.1 rfl
  have hu := mul_le_mul_of_nonneg_left (h.tilt_success A hx ha)
    (prod_nonneg (s := A) (fun j _ => c.limit_nn (joinDir x j) x))
  simp only [prod_mul_distrib]
  unfold expect at hu ⊢
  rw [← Process.run_mul] at hu
  refine le_trans (le_of_eq (Process.run_congr ?_)) (hu.trans_eq ?_)
  · intro t _
    exact mul_left_comm _ _ _
  · exact mul_left_comm _ _ _

theorem Tuning.low_moment (h : c.Tuning) (x : Point n) :
    c.expect (fun t => t.Z x * c.Y x t ^ 24) ≤
      lowConst*(54*(logN (cutoff n)+1)+48)^24 := by
  let b := fun j => c.limit (joinDir x j) x
  have hb (j : Point n) : 0 ≤ b j := c.limit_nn _ _
  have hn (j : Point n) (_ : j ∈ nearSites x) := mul_nonneg (hb j) (c.nonneg j)
  have hp : 0 ≤ lowConst := (exp_pos _).le
  have hu := Process.tilted_power_bound (P := c.process) (l := order n) (s := initial n)
    (Z := fun t => t.Z x) (g := fun j t => b j*hit t j)
    (fun t ht => ((c.reached_final ht).weight_bounds x).1)
    hn (by norm_num : (0:ℝ) ≤ 2) hp (by
      intro t _ j _
      refine ⟨mul_nonneg (hb j) (hit_nn _ _),?_⟩
      exact (mul_le_of_le_one_right (hb j) (by unfold hit; split <;> norm_num)).trans
        (c.limit_le_two _ _)) (h.tilt_weighted x)
  refine hu.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ 24) hp)
  · exact add_nonneg (sum_nonneg hn) (by positivity)
  · exact add_le_add (h.low_mass x) (by norm_num)

end
end RandomGrid.Scan.Params
