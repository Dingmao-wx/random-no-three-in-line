import RandomGrid.RankLimit

/-! Reduction to deterministic estimates. Rank zero gives the upper mean
bound, while all ranks together control the restricted moments. -/
namespace RandomGrid
open Finset Real Filter Topology Coupling
noncomputable section

def weightedCount (p : ℕ → ℝ) (k : ℕ → ℕ) (n : ℕ) :=
  (Z (grid n) (k n) : ℝ) * (p n)^(k n)

structure GridInputs (γ : ℝ) : Prop where
  lower : ∀ (p : ℕ → ℝ) (k : ℕ → ℕ) (x : ℝ), Regime p → 0 < x →
    Tendsto (fun n => (k n : ℝ) / scale p n) atTop (𝓝 x) →
    LowerRate (speed p) (weightedCount p k) (rate γ x)
  ranks : ∀ (p : ℕ → ℝ) (k : ℕ → ℕ) (x : ℝ), Regime p → 0 < x →
    Tendsto (fun n => (k n : ℝ) / scale p n) atTop (𝓝 x) →
    ∀ q : ℝ, 1 < q → q ≤ 2 → RankEstimate γ p k x q

variable {p : ℕ → ℝ} {k : ℕ → ℕ} {γ x q : ℝ}

theorem mean_eq_weighted (p : ℕ → ℝ) (k : ℕ → ℕ) :
    layerMoment p k 1 = weightedCount p k := by
  funext n
  simp only [layerMoment,weightedCount,grid,Real.rpow_one,bern_first]

theorem rank_zero (p : ℕ → ℝ) (k : ℕ → ℕ) (n : ℕ) (hp : 0 ≤ p n) :
    rankTerm p k 2 n 0 = (weightedCount p k n)^2 := by
  have he : covers (layer (grid n) (k n)) ∅ = layer (grid n) (k n) := by
    ext X; simp [covers]
  unfold rankTerm overlapSum weightedCount Z
  rw [powersetCard_zero, sum_singleton,he,Real.rpow_two,Nat.cast_zero,mul_zero,sub_zero,
    mul_comm (2:ℝ), Real.rpow_natCast_mul hp,Real.rpow_two,mul_pow,mul_comm]

theorem RankEstimate.mean_upper (hr : RankEstimate γ p k x 2) (h : Regime p) :
    UpperRate (speed p) (weightedCount p k) (rate γ x) := by
  have hu := hr id (fun _ => 0) strictMono_id (fun _ => Nat.zero_le _) 0
    ⟨le_rfl,zero_le_one⟩ (by simp)
  rw [zero_mul,(endpoints γ x (by norm_num : (0:ℝ)<2)).1] at hu
  intro ε he
  filter_upwards [hu (2*ε) (by positivity),h.prob] with n hn hp
  change rankTerm p k 2 n 0 ≤ exp ((2*rate γ x+2*ε)*speed p n) at hn
  rw [rank_zero p k n hp.1, show (2*rate γ x+2*ε)*speed p n =
    (rate γ x+ε)*speed p n + (rate γ x+ε)*speed p n by ring, exp_add,← pow_two] at hn
  exact le_of_sq_le_sq hn (exp_pos _).le

theorem GridInputs.count (G : GridInputs γ) : CountInputs γ := by
  constructor
  · intro p k x h hx hk
    rw [mean_eq_weighted]
    exact ⟨G.lower p k x h hx hk,(G.ranks p k x h hx hk 2 (by norm_num) le_rfl).mean_upper h⟩
  · intro p k x h hx hk q hq hu A ha b hb ε he
    filter_upwards [h.valid,(G.ranks p k x h hx hk q hq hu).sum_bound h hx hk ha hb ε he]
      with n hp hn
    exact (bern_formula8 n (k n) hp.1 hp.2 _ (sub_pos.mpr hq) (by linarith)).trans hn

def fixedRestricted (b k : ℕ → ℕ) (A : Set ℝ) (q : ℝ) (n : ℕ) :=
  ∑ R ∈ (grid n).powersetCard (b n), fixed (grid n) (b n) R *
    U (layer R (k n)) (fun r => (r:ℝ) / k n ∈ A) (q-1)

def FixedSize (p : ℕ → ℝ) (b : ℕ → ℕ) :=
  ∀ᶠ n in atTop, 0 < b n ∧ b n ≤ (grid n).card ∧ p n = (b n:ℝ) / (grid n).card

theorem RankEstimate.fixed_moment (hr : RankEstimate γ p k x q) (h : Regime p)
    {b : ℕ → ℕ} (hf : FixedSize p b) (hx : 0 < x)
    (hk : Tendsto (fun n => (k n : ℝ) / scale p n) atTop (𝓝 x))
    (hq : 1 < q) (hu : q ≤ 2) {A : Set ℝ} (ha : IsClosed A) {a : ℝ}
    (hb : ∀ z ∈ Set.Icc (0:ℝ) x, z/x ∈ A → Phi γ x q z ≤ a) :
    UpperRate (speed p) (fixedRestricted b k A q) a := by
  intro ε he
  filter_upwards [hf,hr.sum_bound h hx hk ha hb ε he] with n hn hr'
  rw [hn.2.2] at hr'
  exact (fixed_formula8 n (k n) (b n) hn.2.1 hn.1 _ (sub_pos.mpr hq) (by linarith)).trans hr'

end
end RandomGrid
