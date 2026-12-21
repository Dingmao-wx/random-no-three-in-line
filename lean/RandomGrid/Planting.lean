import RandomGrid.Bias
import RandomGrid.Diameter

/-! A two-stage law: sample a full-grid solution uniformly, then condition
on its presence. The identity works for both environment distributions. -/
namespace RandomGrid
open Finset Coupling
noncomputable section

def planted {n : ℕ} (k : ℕ) (w : Finset (Point n) → ℝ)
    (D : Finset (Finset (Point n))) (W : Finset (Point n)) :=
  (∑ X ∈ layer (grid n) k, if X ⊆ W then
    w W / (∑ V ∈ covers D X, w V) else 0) / (Z (grid n) k : ℝ)

theorem planted_eq {n k : ℕ} {w : Finset (Point n) → ℝ}
    {D : Finset (Finset (Point n))} {u : ℝ}
    (hc : ∀ X ∈ layer (grid n) k, (∑ V ∈ covers D X, w V) = u)
    (W : Finset (Point n)) :
    planted k w D W = Bias.plant w (fun V => Z V k) ((Z (grid n) k : ℝ)*u) W := by
  unfold planted Bias.plant
  rw [← sum_filter]
  change (∑ X ∈ inside (layer univ k) W, w W / (∑ V ∈ covers D X, w V)) / _ = _
  rw [inside_grid]
  have he : (∑ X ∈ layer W k, w W / (∑ V ∈ covers D X, w V)) =
      ∑ _X ∈ layer W k, w W / u := by
    apply sum_congr rfl
    intro X hx
    rw [hc X (layer_mono (subset_univ _) hx)]
  rw [he, sum_const, nsmul_eq_mul, ← mul_div_assoc]
  simp only [Z, div_eq_mul_inv, mul_inv_rev]
  ring

theorem planted_bern (n k : ℕ) (p : ℝ) (W : Finset (Point n)) :
    planted k (bern (grid n) p) (grid n).powerset W =
      Bias.plant (bern (grid n) p) (fun V => Z V k)
        (∑ V ∈ (grid n).powerset, bern (grid n) p V * (Z V k : ℝ)) W := by
  unfold grid
  rw [bern_first]
  apply planted_eq
  intro X hx
  rw [bern_contains _ (subset_univ _), (mem_layer.mp hx).1.2]

theorem planted_fixed {n k b : ℕ} (hb : b ≤ (grid n).card) (hk : k ≤ b)
    (W : Finset (Point n)) :
    planted k (fixed (grid n) b) ((grid n).powersetCard b) W =
      Bias.plant (fixed (grid n) b) (fun V => Z V k)
        (∑ V ∈ (grid n).powersetCard b, fixed (grid n) b V * (Z V k : ℝ)) W := by
  unfold grid
  rw [fixed_first n k b hb hk]
  apply planted_eq
  intro X hx
  have he := (mem_layer.mp hx).1.2
  rw [fixed_contains (S := univ) hb (subset_univ _) (he.trans_le hk),he]

theorem planted_event (p : ℕ → ℝ) (k : ℕ → ℕ) (n : ℕ) (A : Finset (Point n) → Prop)
    [DecidablePred A] :
    (∑ W ∈ (grid n).powerset.filter A, planted (k n) (bern (grid n) (p n)) (grid n).powerset W) =
    sizeMass (p n) (k n) A / layerMoment p k 1 n := by
  classical
  simp only [planted_bern, Bias.plant, Bias.collect_div, layerMoment, Real.rpow_one]
  unfold sizeMass
  congr 2
  ext W
  simp only [mem_filter]

end
end RandomGrid
