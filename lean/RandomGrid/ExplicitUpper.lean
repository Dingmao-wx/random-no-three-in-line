import RandomGrid.DualLower

/-! An unconditional application of the projection method with T = 1.
The coefficient 2/π² is a lower bound on the desired cost, and does not
identify the minimizer in the paper. -/
namespace RandomGrid.Directions
open Real Finset Tagged Coupling Filter Topology
noncomputable section

theorem average_one : average (fun _ _ => 1) = 1 := by
  unfold average integral
  simp only [intervalIntegral.integral_const,smul_eq_mul,sum_const,nsmul_eq_mul,
    show (univ : Finset Label).card = 4 by decide]
  norm_num

theorem constant_test : DualLower constant := by
  intro ε he
  refine ⟨fun _ _ _ => 1,1,0,?_,?_⟩
  · constructor
    · norm_num
    · norm_num
    · intros; exact ⟨zero_le_one,le_rfl⟩
    · intros; simp
  · intro x _
    have hc : cubeMean (fun _ _ _ => 1) = fun _ _ => 1 := by
      funext l y
      rw [cubeMean,intervalIntegral.integral_const,smul_eq_mul]
      norm_num
    have hs : traceSq (fun _ _ _ => 1) x = fun _ _ => 1 := by funext l y; simp [traceSq]
    rw [potential,penalty,hc,hs,average_one]
    linarith

variable {p : ℕ → ℝ} {k b : ℕ → ℕ} {γ x q a : ℝ} {A : Set ℝ}

theorem DualLower.ranks (H : DualLower γ) (h : Regime p) (hx : 0 < x)
    (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 x)) (hq : 1 < q) (hu : q ≤ 2) :
    RankEstimate γ p k x q :=
  ((H.projection h hx hk hq hu).entropy h hx hk).ranks h hx hk

theorem DualLower.upper (H : DualLower γ) (h : Regime p) (hx : 0 < x)
    (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 x)) (hq : 1 < q) (hu : q ≤ 2)
    (ha : IsClosed A) (hb : ∀ z ∈ Set.Icc (0:ℝ) x, z/x ∈ A → Phi γ x q z ≤ a) :
    UpperRate (speed p) (restrictedMoment p k A q) a := by
  intro ε he
  filter_upwards [h.valid,(H.ranks h hx hk hq hu).sum_bound h hx hk ha hb ε he] with n hp hn
  exact (bern_formula8 n (k n) hp.1 hp.2 _ (sub_pos.mpr hq) (by linarith)).trans hn

theorem explicit_moments (h : Regime p) (hf : FixedSize p b) (hx : 0 < x)
    (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 x)) (hq : 1 < q) (hu : q ≤ 2)
    (ha : IsClosed A) (hb : ∀ z ∈ Set.Icc (0:ℝ) x, z/x ∈ A → Phi (2/π^2) x q z ≤ a) :
    UpperRate (speed p) (restrictedMoment p k A q) a ∧
    UpperRate (speed p) (fixedRestricted b k A q) a :=
  ⟨constant_test.upper h hx hk hq hu ha hb,
    (constant_test.ranks h hx hk hq hu).fixed_moment h hf hx hk hq hu ha hb⟩

theorem explicit_mean (h : Regime p) (hx : 0 < x)
    (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 x)) :
    UpperRate (speed p) (layerMoment p k 1) (x - 2/π^2*x^3) := by
  rw [mean_eq_weighted]
  exact (constant_test.ranks h hx hk (by norm_num : (1:ℝ)<2) le_rfl).mean_upper h

end
end RandomGrid.Directions
