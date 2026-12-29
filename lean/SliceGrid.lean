import SliceTheorems
import GridConditioning

/-! A finite estimate for the original collinear-triple model. -/
namespace SliceLaw
open Finset Conditioning Conditioning.Square RandomGrid
noncomputable section

theorem same_isolates {α : Type*} [Fintype α] [DecidableEq α] (H : Finset (Finset α)) :
    isolates H = iso H := by
  funext S
  ext x
  simp only [isolates,iso,core,mem_sdiff,mem_filter]
  constructor
  · rintro ⟨hx,h⟩
    refine ⟨hx,?_⟩
    rintro ⟨_,e,m,sub,xe⟩
    exact h e m xe sub
  · rintro ⟨hx,h⟩
    exact ⟨hx,fun e m xe sub => h ⟨hx,e,m,sub,xe⟩⟩

/-- The host, edges and output use the existing grid definitions. -/
theorem grid_bound (n : ℕ) {k d q : ℕ} (hp : 0 < q)
    (hd : 0 < d) (hdk : d ≤ k) (hk : k+q ≤ n^2) :
    variation univ (iso (triples n)) q k ≤
      constant 2 q * ((↑(k+q) : ℝ) / ((d:ℝ) * ↑(k+q-d)))^q *
        avg univ d (fun S => ((iso (triples n) S).card : ℝ)^q) := by
  have size : (univ : Finset (Point n)).card = n^2 := by
    simp [Point,Fintype.card_prod,pow_two]
  have bd := earlier_moment univ (triples n) (r := 2) triple_rank hp hd hdk (hk.trans size.ge)
  rwa [same_isolates] at bd

/-- With an earlier slice at least half as large, any lower bound h on the gap
    gives an explicit h^(-q) bound. There is no asymptotic assumption here. -/
theorem grid_window (n : ℕ) {k d q h : ℕ} (hp : 0 < q)
    (hd : 0 < d) (hdk : d ≤ k) (hk : k+q ≤ n^2)
    (half : k+q ≤ 2*d) (gap : h ≤ k+q-d) (pos : 0 < h) :
    variation univ (iso (triples n)) q k ≤
      constant 2 q * ((2:ℝ)/h)^q *
        avg univ d (fun S => ((iso (triples n) S).card : ℝ)^q) := by
  have a : 0 < (↑(k+q-d) : ℝ) := by exact_mod_cast pos.trans_le gap
  have le : (↑(k+q) : ℝ) / ((d:ℝ) * ↑(k+q-d)) ≤ 2 / (h:ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (Nat.mul_le_mul half gap).trans_eq (Nat.mul_assoc _ _ _)
  exact (grid_bound n hp hd hdk hk).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) le _)
      (by unfold constant; positivity)) (by unfold avg; positivity))

end
end SliceLaw
