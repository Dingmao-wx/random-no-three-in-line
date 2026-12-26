import RegionalPrice

/-! Uniform Poisson bounds for a direct comparison on low-mass regions. -/
namespace Conditioning.Bridges
open Filter Topology Finset Real Decouple Stein Slices
noncomputable section
open scoped Classical
variable {α : Type*} [DecidableEq α] [Fintype α] {m B k S : ℕ}
variable {p a b c δ A : ℝ}
variable {H : Finset (Finset α)} {r : Finset α → ℕ} {w : Score α}
variable {U : List (Finset α)} {F : Finset α} {f : ℕ → List ℕ → ℝ}

theorem constant_solution {μ : ℝ} (hm : 0 < μ) {g : ℕ → ℝ}
    (hg : ∀ j, |g j| ≤ 1) (j : ℕ) : |solution μ g j| ≤ 9 := by
  by_cases h : 1/2 ≤ μ
  · refine (solution_bound hm hg j).trans ((div_le_iff₀ (Real.sqrt_pos.mpr hm)).mpr ?_)
    have hx : 2/3 ≤ √μ := (Real.le_sqrt (by norm_num) hm.le).mpr (by linarith)
    linarith
  cases j with
  | zero => simp [solution]
  | succ k =>
    have hp := (hasSum_nat_add_iff' (k+1)).mpr (poisson_total μ)
    have ha := (hasSum_nat_add_iff' (k+1)).mpr (poisson_first μ)
    have ht := ha.sub (hp.mul_left μ)
    have he : μ - ∑ i ∈ range (k+1), (i:ℝ)*poissonMass μ i -
        μ*(1-∑ i ∈ range (k+1), poissonMass μ i) = μ*poissonMass μ k := by
      have h0 := Stein.flux μ k
      simp only [sub_mul,sum_sub_distrib,← mul_sum] at h0
      linarith
    rw [he] at ht
    have hl : (1:ℝ)/2*(1-∑ i ∈ range (k+1), poissonMass μ i) ≤ μ*poissonMass μ k := by
      refine hasSum_le ?_ (hp.mul_left (1/2)) ht
      intro i
      rw [← sub_mul]
      refine mul_le_mul_of_nonneg_right ?_ (pm_pos hm _).le
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) i,Nat.cast_nonneg (α := ℝ) k]
    have hk := mul_pos hm (pm_pos hm k)
    rw [solution,abs_div,abs_of_pos hk,div_le_iff₀ hk]
    linarith only [center_tail hm hg k,hl,hk]

theorem constant_direct {ι X : Type*} {I : List ι} {i : ι} {A : Action ι X}
    (u : Coordinate A i) {P : (X → ℝ) →ₗ[ℝ] ℝ} {μ x y : ℝ}
    (hm : 0 < μ) (he : Equation u P I μ x y) {g : X → ℝ} (hg : Bounded g 1) :
    |P g - P (replaceAt u μ g)| ≤ x*9 + y*18 := by
  have h : Bounded (solveAt u μ g) 9 := fun _ => constant_solution hm (fun _ => hg _) _
  rw [← map_sub,solve_identity u hm,map_sub,map_smul,smul_eq_mul]
  apply he _ _ _ (by norm_num) (by norm_num) h
  intro j _ z
  exact (abs_sub ..).trans ((add_le_add (h _) (h _)).trans (by norm_num))

variable {v : ℝ}
variable (D : ListMoves H r m p a b c)
variable (E : ChannelBounds H m B k p a b c A δ)
variable (hv : 0 ≤ v) (hsr : ∀ F : Finset α, F.Nonempty →
  sourceCost (freeWeight H F) m p ≤ v * √(hMean H F p))
include D E hv hsr

set_option maxHeartbeats 600000 in
theorem constant_head (hs : (F::U).Pairwise Disjoint) (hn : F.Nonempty)
    (hf : ∀ i t, |f i t| ≤ 1) :
    |slice univ (m+1) (fun s => f (r s) (hCounts H (F::U) s)) -
      slice univ (m+1) (fun s => Stein.mean (hMean H F p)
        (fun j => f (r s) (j :: hCounts H U s)))| ≤
      (9*a+18*(b+c))*hMean H F p + 9*v*√(hMean H F p) := by
  have hp := h_positive H D.legal E.hp D.upper hn
  obtain ⟨P⟩ := D.family (F::U) hs
  let i : Fin (U.length+1) := 0
  let ch := tallyChannel (F::U).get H r D.rank (h_separate hs) i hp
    ((hsr F hn).trans (scale_channel hp le_rfl hv))
    ((E.target F hn).trans (scale_channel hp le_rfl (by norm_num)))
  have hh := constant_direct ch.count ch.positive (moves_equation P ch)
    (g := listTest (F::U).length f) (fun _ => hf _ _)
  have h₁ (s) : listTest (F::U).length f (observe H r (tally (F::U).get) s) =
      f (r s) (hCounts H (F::U) s) := by rw [listTest,h_read]; rfl
  have h₂ : hMean H F p*(a+v/√(hMean H F p))*9 + hMean H F p*(b+c)*18 =
      (9*a+18*(b+c))*hMean H F p + 9*v*√(hMean H F p) := by
    have hx := Real.sqrt_pos.mpr hp
    have hy : hMean H F p*(v/√(hMean H F p)) = v*√(hMean H F p) := by
      rw [← mul_div_assoc,div_eq_iff hx.ne',mul_assoc,Real.mul_self_sqrt hp.le,mul_comm]
    rw [mul_add,hy]
    ring
  rw [← h₂]
  simpa only [ch,tallyChannel,i,law,LinearMap.coe_mk,AddHom.coe_mk,h₁,replaceAt,h_update,
    List.get_cons_zero,hMean] using hh

end
end Conditioning.Bridges
