import JanossySeries

/-! A Janossy recursion for marked sums taking values in an additive space. -/
namespace Conditioning.Pattern
open Finset Filter Topology
noncomputable section
variable {Z M : Type*} [AddCommMonoid M] {μ : ℝ}
  {I : (Z → ℝ) → ℝ} {ψ : Z → M} {f : M → ℝ}

def poissonLayer (μ : ℝ) (I : (Z → ℝ) → ℝ) (ψ : Z → M) (f : M → ℝ) : ℕ → M → ℝ
  | 0, a => Real.exp (-μ) * f a
  | k+1, a => I (fun z => poissonLayer μ I ψ f k (a + ψ z)) / ((k:ℝ)+1)

def poissonTest (μ : ℝ) (I : (Z → ℝ) → ℝ) (ψ : Z → M) (f : M → ℝ) :=
  ∑' k, poissonLayer μ I ψ f k 0

variable [TopologicalSpace Z] [TopologicalSpace M] [ContinuousAdd M]
  {β : ℕ → Type*} [∀ n, DecidableEq (β n)] [∀ n, Fintype (β n)]
  {p : ∀ n, β n → ℝ} {m : ∀ n, β n → Z}

/-- Sequential convergence against moving bounded tests. -/
def TestsConverge {β : ℕ → Type*} [∀ n, Fintype (β n)]
    (p : ∀ n, β n → ℝ) (m : ∀ n, β n → Z) (I : (Z → ℝ) → ℝ) :=
  ∀ (u : ℕ → Z → ℝ) (g : Z → ℝ), (∀ᶠ n in atTop, ∀ z, |u n z| ≤ 1) →
    (∀ (z : ℕ → Z) (x : Z), Tendsto z atTop (𝓝 x) →
      Tendsto (fun n => u n (z n)) atTop (𝓝 (g x))) →
    Tendsto (fun n => ∑ x, p n x * u n (m n x)) atTop (𝓝 (I g))

theorem layer_limit (hp : ∀ᶠ n in atTop, ∀ x, p n x ∈ Set.Icc (0:ℝ) 1)
    (hs : Tendsto (fun n => ∑ x, p n x ^ 2) atTop (𝓝 0))
    (he : Tendsto (fun n => fieldWeight (p n) ∅) atTop (𝓝 (Real.exp (-μ))))
    (hi : TestsConverge p m I) (hψ : Continuous ψ)
    (hf : ∀ a, |f a| ≤ 1) (hc : Continuous f) (k : ℕ) {a : ℕ → M} {b : M}
    (ha : Tendsto a atTop (𝓝 b)) :
    Tendsto (fun n => janossy (p n) (ψ ∘ m n) (fun s => f (a n + s)) k)
      atTop (𝓝 (poissonLayer μ I ψ f k b)) := by
  induction k generalizing a b with
  | zero =>
    simp only [janossy_start,add_zero,poissonLayer]
    exact he.mul ((hc.tendsto b).comp ha)
  | succ k ih =>
    let u (n : ℕ) (z : Z) := janossy (p n) (ψ ∘ m n) (fun s => f (a n + (ψ z + s))) k
    have hu : ∀ᶠ n in atTop, ∀ z, |u n z| ≤ 1 :=
      hp.mono fun n hn z => janossy_le hn _ (fun s => hf (a n + (ψ z + s))) _
    have hh := hi u (fun z => poissonLayer μ I ψ f k (b + ψ z)) hu (by
      intro z x hz
      simpa only [u,Function.comp_apply,add_assoc] using
        ih (ha.add ((hψ.tendsto x).comp hz)))
    let r (n : ℕ) := janossy (p n) (ψ ∘ m n) (fun s => f (a n + s)) (k+1)
    have ht : Tendsto (fun n => ((k:ℝ)+1)*r n - ∑ x, p n x * u n (m n x)) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      have hz := hs.const_mul 2
      rw [mul_zero] at hz
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
        (Eventually.of_forall fun _ => norm_nonneg _) ?_
      filter_upwards [hp] with n hn
      rw [Real.norm_eq_abs]
      exact janossy_step hn (ψ ∘ m n) (fun s => hf (a n + s)) k
    have hd := (ht.add hh).div_const ((k:ℝ)+1)
    simp only [sub_add_cancel,zero_add,mul_div_cancel_left₀ _ (by positivity : (k:ℝ)+1 ≠ 0)] at hd
    exact hd

theorem marked_sum_limit (hp : ∀ᶠ n in atTop, ∀ x, p n x ∈ Set.Icc (0:ℝ) 1)
    (hm : Tendsto (fun n => ∑ x, p n x) atTop (𝓝 μ))
    (hs : Tendsto (fun n => ∑ x, p n x ^ 2) atTop (𝓝 0))
    (he : Tendsto (fun n => fieldWeight (p n) ∅) atTop (𝓝 (Real.exp (-μ))))
    (hi : TestsConverge p m I) (hψ : Continuous ψ)
    (hf : ∀ a, |f a| ≤ 1) (hc : Continuous f) :
    Summable (fun k => poissonLayer μ I ψ f k 0) ∧
    Tendsto (fun n => evaluate (fieldWeight (p n)) id
      (fun S => f (∑ x ∈ S, ψ (m n x)))) atTop (𝓝 (poissonTest μ I ψ f)) := by
  refine janossy_sum_limit hp hm hf ?_
  intro k
  simpa only [zero_add] using layer_limit hp hs he hi hψ hf hc k
    (tendsto_const_nhds (x := (0:M)))

end
end Conditioning.Pattern
