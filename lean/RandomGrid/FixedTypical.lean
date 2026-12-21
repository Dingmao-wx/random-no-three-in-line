import RandomGrid.FixedMoments
import RandomGrid.MaximumLimit
import RandomGrid.PairLimit

/-! Almost sure fixed-size statements with arbitrary dependence across sizes. -/
namespace RandomGrid
open Filter Finset Real Topology Coupling MeasureTheory
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℕ → ℝ} {R : (n : ℕ) → Ω → Finset (Point n)}
    {k B : ℕ → ℕ} {γ x δ b s : ℝ}

def FixedLaw (μ : Measure Ω) (B : ℕ → ℕ) (R : (n : ℕ) → Ω → Finset (Point n)) : Prop :=
  ∀ᶠ n in atTop, ∀ A : Finset (Point n) → Prop,
    μ.real {ω | A (R n ω)} = fixedProb (B n) A

theorem FixedLaw.avoid (law : FixedLaw μ B R) (hf : FixedSize p B) (h : Regime p)
    {c : ℝ} (hc : 0 < c) (A : (n : ℕ) → Finset (Point n) → Prop)
    (ha : ∀ᶠ n in atTop, prob (grid n) (p n) (A n) ≤ exp (-(c * speed p n))) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ¬ A n (R n ω) := by
  have he : 0 < c/2 := by positivity
  apply h.ae_avoid he (fun n => {ω | A n (R n ω)})
  filter_upwards [law,ha,hf.events h he] with n hl hn hu
  refine (hl (A n)).le.trans ((hu _).trans ((mul_le_mul_of_nonneg_left hn (exp_pos _).le).trans ?_))
  rw [← exp_add]
  exact le_of_eq (congrArg exp (by ring))

theorem FixedLaw.markov (law : FixedLaw μ B R) (hf : FixedSize p B) (h : Regime p)
    (F : (n : ℕ) → Finset (Point n) → ℝ) (hnn : ∀ n W, 0 ≤ F n W)
    {a b : ℝ} (hu : UpperRate (speed p) (avg p F) a) (hb : a < b) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, F n (R n ω) < exp (b * speed p n) := by
  have hc : 0 < (b-a)/2 := by linarith
  simp only [← not_le]
  apply law.avoid hf h hc (fun n W => exp (b * speed p n) ≤ F n W)
  filter_upwards [h.prob, hu _ hc] with n hp hh
  apply le_of_mul_le_mul_right _ (exp_pos (b * speed p n))
  refine (markov_grid hp (F n) (hnn n) _).trans (hh.trans ?_)
  rw [← exp_add]
  exact le_of_eq (congrArg exp (by ring))

theorem CountInputs.fixed_ae_lower (H : CountInputs γ) (hg : 0 ≤ γ) (h : Regime p)
    (hf : FixedSize p B) (law : FixedLaw μ B R) (hx : 0 < x) (hs : γ*x^2 < 1)
    (hk : Tendsto (fun n => (k n : ℝ) / scale p n) atTop (𝓝 x)) (hb : b < rate γ x) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, exp (b * speed p n) ≤ (Z (R n ω) (k n) : ℝ) := by
  simp only [← not_lt]
  apply law.avoid hf h zero_lt_one (fun n W => (Z W (k n) : ℝ) < exp (b * speed p n))
  filter_upwards [H.lower_deviation hg h hx hs hk hb 1] with n hn using hn.le

theorem CountInputs.fixed_ae_upper (H : CountInputs γ) (h : Regime p)
    (hf : FixedSize p B) (law : FixedLaw μ B R) (hx : 0 < x)
    (hk : Tendsto (fun n => (k n : ℝ) / scale p n) atTop (𝓝 x)) (hb : rate γ x < b) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, (Z (R n ω) (k n) : ℝ) < exp (b * speed p n) := by
  apply law.markov hf h (fun n W => (Z W (k n) : ℝ)) (fun _ _ => Nat.cast_nonneg _) _ hb
  simpa only [UpperRate, avg, layerMoment, Real.rpow_one] using (H.mean p k x h hx hk).2

theorem CountInputs.fixed_ae_count (H : CountInputs γ) (hg : 0 ≤ γ) (h : Regime p)
    (hf : FixedSize p B) (law : FixedLaw μ B R) (hx : 0 < x) (hs : γ*x^2 < 1)
    (hk : Tendsto (fun n => (k n : ℝ) / scale p n) atTop (𝓝 x)) :
    ∀ᵐ ω ∂μ, (∀ᶠ n in atTop, 0 < Z (R n ω) (k n)) ∧
      Tendsto (fun n => log (Z (R n ω) (k n) : ℝ) / speed p n) atTop (𝓝 (rate γ x)) := by
  have hp : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, (0:ℝ) < Z (R n ω) (k n) := by
    filter_upwards [H.fixed_ae_lower hg h hf law hx hs hk (sub_lt_self _ zero_lt_one)] with ω hω
    filter_upwards [hω] with n hn using (exp_pos _).trans_le hn
  rw [Filter.eventually_and]
  constructor
  · simpa only [Nat.cast_pos] using hp
  · apply ae_tendsto_real (f := fun ω n => log (Z (R n ω) (k n) : ℝ) / speed p n)
    · intro a ha
      obtain ⟨b',hab,hb⟩ := exists_between ha
      filter_upwards [H.fixed_ae_lower hg h hf law hx hs hk hb] with ω hω
      filter_upwards [hω, h.speed_top.eventually_gt_atTop 0] with n hn hv
      have hh := log_le_log (exp_pos _) hn
      rw [log_exp] at hh
      exact hab.trans_le ((le_div_iff₀ hv).mpr hh)
    · intro a ha
      filter_upwards [hp, H.fixed_ae_upper h hf law hx hk ha] with ω hp' hω
      filter_upwards [hω, hp', h.speed_top.eventually_gt_atTop 0] with n hn hpn hv
      have hh := log_lt_log hpn hn
      rw [log_exp] at hh
      exact (div_lt_iff₀ hv).mpr hh

theorem CountInputs.fixed_ae_overlap (H : CountInputs γ) (hg : 0 ≤ γ) (h : Regime p)
    (hf : FixedSize p B) (law : FixedLaw μ B R) (hx : 0 < x) (hs : γ*x^2 < 1)
    (hk : Tendsto (fun n => (k n : ℝ) / scale p n) atTop (𝓝 x)) (hd : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, 0 < Z (R n ω) (k n) ∧
      pairProb (layer (R n ω) (k n)) (fun r => δ * k n ≤ (r : ℝ)) ≤
        exp (-(c * speed p n)) := by
  obtain ⟨q,b,hq,hu,hb,hm⟩ := H.left_gap hg h hx hs hk hd
  have hqp := zero_lt_one.trans hq
  have hdiv : b / q < rate γ x := (div_lt_iff₀ hqp).mpr (by rwa [mul_comm (rate γ x)])
  obtain ⟨a,ha,ha'⟩ := exists_between hdiv
  have hba := (div_lt_iff₀ hqp).mp ha
  obtain ⟨t,hbt,hta⟩ := exists_between hba
  let F := fun n (W : Finset (Point n)) =>
    U (layer W (k n)) (fun r => (r:ℝ) / k n ∈ Set.Ici δ) (q-1)
  have hu' : UpperRate (speed p) (avg p F) b := hm
  refine ⟨a*q-t,sub_pos.mpr hta,?_⟩
  filter_upwards [H.fixed_ae_lower hg h hf law hx hs hk ha',
    law.markov hf h F (fun _ _ => U_nonneg _ _ _) hu' hbt] with ω hl hf
  filter_upwards [hl,hf,h.layer_pos hx hk] with n hz hf' hk'
  have hp := (exp_pos _).trans_le hz
  have hz' : 0 < Z (R n ω) (k n) := by exact_mod_cast hp
  have he : (fun r : ℕ => δ * k n ≤ (r : ℝ)) =
      (fun r : ℕ => (r:ℝ) / k n ∈ Set.Ici δ) := by
    funext r
    exact propext (le_div_iff₀ hk').symm
  refine ⟨hz',?_⟩
  rw [he]
  refine le_trans (pairProb_le (card_pos.mp hz') _ (sub_pos.mpr hq) (by linarith)) ?_
  rw [show 1+(q-1)=q by ring]
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hp q)).mpr
  refine hf'.le.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (exp_pos _).le hz hqp.le)
    (exp_pos _).le)
  rw [← exp_mul, ← exp_add]
  exact le_of_eq (congrArg exp (by ring))

theorem CountInputs.fixed_ae_maximum (H : CountInputs γ) (hg : 0 < γ) (h : Regime p)
    (hf : FixedSize p B) (law : FixedLaw μ B R) (hs : 0 < s) (hcrit : γ*s^2 = 1) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => (M (R n ω) : ℝ) / scale p n) atTop (𝓝 s) := by
  apply ae_tendsto_real (f := fun ω n => (M (R n ω) : ℝ) / scale p n)
  · intro a ha
    obtain ⟨y,hy,hy'⟩ := exists_between (max_lt ha hs)
    have hy0 := (le_max_right _ _).trans_lt hy
    have hay := (le_max_left _ _).trans_lt hy
    have hsub : γ*y^2 < 1 := by
      rw [← hcrit]
      exact mul_lt_mul_of_pos_left (by nlinarith) hg
    have hk := h.round_layer hy0
    filter_upwards [H.fixed_ae_count hg.le h hf law hy0 hsub hk] with ω hω
    filter_upwards [hω.1, hk.eventually_const_lt hay, h.scale_top.eventually_gt_atTop 0]
      with n hz hn hm
    refine lt_of_lt_of_le hn (div_le_div_of_nonneg_right ?_ hm.le)
    exact_mod_cast (hit_iff _ _).mp hz
  · intro a ha
    obtain ⟨y,hy,hy'⟩ := exists_between ha
    have hy0 := hs.trans hy
    have hab : 1 < γ*y^2 := by
      rw [← hcrit]
      exact mul_lt_mul_of_pos_left (by nlinarith) hg
    have hneg : rate γ y < 0 := by
      unfold rate
      nlinarith [mul_lt_mul_of_pos_right hab hy0]
    have hk := h.round_layer hy0
    filter_upwards [H.fixed_ae_upper h hf law hy0 hk hneg] with ω hω
    filter_upwards [hω, hk.eventually_lt_const hy', h.scale_top.eventually_gt_atTop 0]
      with n hz hn hm
    rw [zero_mul, exp_zero] at hz
    have hz' : Z (R n ω) ⌈y * scale p n⌉₊ < 1 := by exact_mod_cast hz
    have hh : M (R n ω) < ⌈y * scale p n⌉₊ := by
      rw [← not_le, ← hit_iff]
      omega
    refine lt_trans (div_lt_div_of_pos_right ?_ hm) hn
    exact_mod_cast hh

theorem CountInputs.fixed_ae_threshold (H : CountInputs γ) (hg : 0 < γ) (h : Regime p)
    (hf : FixedSize p B) (law : FixedLaw μ B R) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => (M (R n ω) : ℝ) / scale p n) atTop (𝓝 (threshold γ)) :=
  H.fixed_ae_maximum hg h hf law (threshold_spec hg).1 (threshold_spec hg).2

end
end RandomGrid
