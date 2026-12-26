import PoissonEnvelope

/-! Poisson comparison for arbitrary coordinatewise Lipschitz offsets.
No boundedness or integrability assumption on the offset is needed. -/
namespace Conditioning.Bridges
open Filter Topology Finset Real Decouple Stein Slices
noncomputable section
open scoped Classical
variable {α : Type*} [DecidableEq α] [Fintype α] {m B k S : ℕ}
variable {p a b c δ A : ℝ}
variable {H : Finset (Finset α)} {r : Finset α → ℕ} {w : Score α}
variable {U : List (Finset α)} {F : Finset α} {f : ℕ → List ℕ → ℝ}

variable {K z : ℝ} {φ g h : List ℕ → ℝ}

def CountLip (K : ℝ) (φ : List ℕ → ℝ) :=
  ∀ u t : List ℕ, LipLine K (fun i => φ (u ++ i::t))

theorem count_average {μ : ℝ} (hm : 0 ≤ μ) (hl : CountLip K φ) :
    CountLip K (fun t => Stein.mean μ (fun i => φ (i::t))) := by
  intro u t i j
  exact line_contract hm (hl [] (u ++ i::t)) (hl [] (u ++ j::t))
    (fun k => hl (k::u) t i j)

theorem product_envelope (hp : 0 ≤ p) (hu : p ≤ 1) (hs : U.Pairwise Disjoint)
    (hK : 0 ≤ K) (hl : CountLip K φ) (ha : 0 ≤ a)
    (hg : ∀ i, |g i| ≤ 1) (hh : ∀ i, |h i| ≤ 1)
    (hd : ∀ i, |g i-h i| ≤ b + a*(φ i-z)^2) :
    |hProduct H p U g - hProduct H p U h| ≤
      b + a*(K^2*hMean H (footprint U) p + (hProduct H p U φ-z)^2) := by
  induction U generalizing φ g h b with
  | nil =>
    have ht : 0 ≤ hMean H (footprint []) p := total_pos _ hp hu
    simp only [hProduct]
    exact (hd []).trans (by linarith only [mul_nonneg ha (mul_nonneg (sq_nonneg K) ht)])
  | cons F U ih =>
    have hm : 0 ≤ hMean H F p := total_pos _ hp hu
    let av := fun (G : List ℕ → ℝ) t => Stein.mean (hMean H F p) (fun i => G (i::t))
    have hg' : ∀ t, |av g t| ≤ 1 := fun _ => Square.mean_unit hm (fun _ => hg _)
    have hh' : ∀ t, |av h t| ≤ 1 := fun _ => Square.mean_unit hm (fun _ => hh _)
    have hd' (t) : |av g t - av h t| ≤ (b+a*(K^2*hMean H F p)) + a*(av φ t-z)^2 := by
      have hv := line_envelope hm hK (hl [] t) ha (g := fun i => g (i::t))
        (h := fun i => h (i::t)) (fun _ => hg _) (fun _ => hh _) (fun i => hd (i::t))
      exact hv.trans_eq (by unfold av; simp only [List.nil_append]; ring)
    rw [hMean_cons hs]
    exact (ih (List.pairwise_cons.mp hs).2 (count_average hm hl) hg' hh' hd').trans_eq
      (by simp only [hProduct]; ring)

theorem mean_constant (μ t : ℝ) : Stein.mean μ (fun _ => t) = t := by
  have hx := (poisson_total μ).mul_right t
  rw [one_mul] at hx
  exact hx.tsum_eq

theorem product_constant (H : Finset (Finset α)) (p t : ℝ) (Y : List (Finset α)) :
    hProduct H p Y (fun _ => t) = t := by
  induction Y with
  | nil => rfl
  | cons F U ih =>
    rw [hProduct]
    simp only [mean_constant]
    exact ih

theorem product_pair (hp : 0 ≤ p) (hu : p ≤ 1) (hs : U.Pairwise Disjoint)
    (hm : 0 < hMean H univ p) (hK : 0 < K) (hl : CountLip K φ) (ha : 0 ≤ a)
    {G : List ℕ → List ℕ → ℝ} (hg : ∀ t, |g t| ≤ 1) (hG : ∀ u t, |G u t| ≤ 1)
    (hd : ∀ u t, |g t-G u t| ≤ a*|φ t-φ u| + b) :
    |hProduct H p U g - hProduct H p U (fun u => hProduct H p U (G u))| ≤
      a*(K*√(2*hMean H univ p)) + b := by
  let Q := hProduct H p U
  let V := K^2*hMean H (footprint U) p
  let d := K*√(2*hMean H univ p)
  have hd0 : 0 < d := by unfold d; positivity
  let l := a/(2*d)
  have hl0 : 0 ≤ l := by unfold l; positivity
  have h1 (u t) : |g t-G u t| ≤ (b+l*d^2) + l*(φ t-φ u)^2 := by
    have hy : a = 2*l*d := by unfold l; field_simp; ring
    refine (hd u t).trans ?_
    have hv := mul_nonneg hl0 (sq_nonneg (d-|φ t-φ u|))
    rw [sub_sq,sq_abs] at hv
    rw [hy]
    linarith only [hv]
  have h2 (u) : |Q g - Q (G u)| ≤ b+l*d^2+l*V + l*(φ u-Q φ)^2 := by
    have ht := product_envelope (H := H) hp hu hs hK.le hl hl0 hg (hG u) (h1 u)
    change |Q g - Q (G u)| ≤ b+l*d^2 + l*(V+(Q φ-φ u)^2) at ht
    linarith only [ht]
  have h3 := product_envelope (H := H) hp hu hs hK.le hl hl0
    (g := fun _ => Q g) (h := fun u => Q (G u)) (fun _ => product_unit H U hp hu hg)
    (fun u => product_unit H U hp hu (hG u)) h2
  change |Q (fun _ => Q g) - Q (fun u => Q (G u))| ≤
    b+l*d^2+l*V + l*(V+(Q φ-Q φ)^2) at h3
  rw [show Q (fun _ => Q g) = Q g from product_constant _ _ _ _] at h3
  have h4 : 2*V ≤ d^2 := by
    unfold V d
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (below_whole H (footprint U) hp hu) (sq_nonneg K)]
  have hy : a = 2*l*d := by unfold l; field_simp; ring
  refine h3.trans ?_
  change _ ≤ a*d+b
  rw [hy]
  linarith only [mul_le_mul_of_nonneg_left h4 hl0]

end
end Conditioning.Bridges
