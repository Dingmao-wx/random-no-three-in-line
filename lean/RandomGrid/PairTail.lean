import RandomGrid.GrowLower

/-! Iterate the marked extension estimate. No independence between
success indicators and trials is assumed. -/
namespace RandomGrid.Scan.Params
open Finset Real
noncomputable section
open scoped Classical
variable {n H L : ℕ} (c : Params n)
attribute [local irreducible] options

def stepCost (c : Params n) (H L : ℕ) :=
  extension n H (9*(c.E:ℝ)^2+L)/n

theorem stepCost_nn (hn : 0 < n) (c : Params n) (H L : ℕ) : 0 ≤ c.stepCost H L := by
  have hh := Directions.logN_nn hn
  unfold stepCost extension
  positivity

theorem excess_bound (hn : 0 < n) (hu : ∀ i, c.u i ≤ (1/2)/(n:ℝ))
    (hr : 0 < c.ρ) (hr' : c.ρ ≤ 1) (hb : L*c.β ≤ c.ρ/2)
    (hh : 0 < H) (x y : Point n) (m : ℕ) (F : Finset (Point n)) (hf : F.card+3*m ≤ L) :
    c.expect (c.excess x y F) ≤
      productCost L*(c.stepCost H L/(c.ρ/2))^m*(∏ i ∈ F, c.u i) := by
  induction m generalizing F with
  | zero =>
    rw [pow_zero,mul_one]
    refine le_trans (Process.run_mono ?_) (c.mark_product hr' F (by omega))
    intro s hs
    unfold excess
    split
    · exact le_rfl
    · exact (c.reached_final hs).marked_nn F
  | succ m ih =>
    let D := c.stepCost H L
    let R := productCost L*(D/(c.ρ/2))^m
    have hD : 0 ≤ D := c.stepCost_nn hn H L
    have hR : 0 ≤ R := by unfold R productCost; positivity
    have hl : F.card ≤ L := by omega
    have ht : F.card*c.β ≤ c.ρ/2 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hl) c.beta.1).trans hb
    have hm : c.ρ/2*c.expect (c.excess x y F) ≤
        c.grow x y F (fun T => c.expect (c.excess x y T)) := by
      rw [← c.grow_expect x y F (c.excess x y),expect,← Process.run_mul]
      exact Process.run_mono (fun s hs => (c.reached_final hs).grow_lower x y ht)
    have hi := c.grow_mono x y F (f := fun T => c.expect (c.excess x y T))
      (g := fun T => R*(∏ i ∈ T, c.u i)) (fun i A B h =>
        ih _ (by have := h.size; omega))
    rw [c.grow_mul] at hi
    have hj := (hm.trans hi).trans (mul_le_mul_of_nonneg_left (c.grow_cost x y F hu hn hh hl) hR)
    apply le_of_mul_le_mul_left _ (show 0 < c.ρ/2 by positivity)
    refine hj.trans_eq ?_
    change R*((∏ i ∈ F, c.u i)*D) = _
    rw [pow_succ]
    unfold R D
    field_simp
    ring

theorem Q_tail (hn : 0 < n) (hu : ∀ i, c.u i ≤ (1/2)/(n:ℝ))
    (hr : 0 < c.ρ) (hr' : c.ρ ≤ 1) (hb : 108*c.β ≤ c.ρ/2)
    (hh : 0 < H) (x y : Point n) :
    c.chance (c.violation x y) ≤ productCost 108*(c.stepCost H 108/(c.ρ/2))^36 := by
  have he := c.excess_bound (L := 108) hn hu hr hr' (by exact_mod_cast hb)
    hh x y 36 ∅ (by simp)
  simpa only [excess,markedProduct,prod_empty,mul_one,chance] using he

end
end RandomGrid.Scan.Params
