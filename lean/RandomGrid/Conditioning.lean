import RandomGrid.SizeMode
import RandomGrid.AlmostSure

/-! Conditioning the independent law on its integral mean costs exp(o(v)).
This transfers upper bounds even for events that are not monotone. -/
namespace RandomGrid
open Finset Real Filter Topology Coupling
noncomputable section

variable {p : ℕ → ℝ} {b k : ℕ → ℕ} {a x γ : ℝ}

def fixedAvg (b : ℕ → ℕ) (F : (n : ℕ) → Finset (Point n) → ℝ) (n : ℕ) :=
  ∑ W ∈ (grid n).powersetCard (b n), fixed (grid n) (b n) W * F n W

def fixedProb {n : ℕ} (b : ℕ) (A : Finset (Point n) → Prop) : ℝ := by
  classical
  exact ∑ W ∈ ((grid n).powersetCard b).filter A, fixed (grid n) b W

theorem Regime.strict (h : Regime p) : ∀ᶠ n in atTop, p n < 1 := by
  filter_upwards [h.valid, (h.tilt_valid (by norm_num : (0:ℝ)<2)).valid,
    h.grows.eventually_gt_atTop 0] with n hp ht hd
  have he : 1 < exp ((2-1)*depth p n) := one_lt_exp_iff.mpr (by linarith)
  exact lt_of_lt_of_le (lt_mul_of_one_lt_right hp.1 he) ht.2

theorem Regime.grid_cost (h : Regime p) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ((grid n).card:ℝ)+1 ≤ exp (ε*speed p n) := by
  filter_upwards [h.speed_over_log.eventually_ge_atTop (3/ε),
    logN_top.eventually_gt_atTop 0,eventually_ge_atTop (2:ℕ)] with n hv hl hn
  have hh := (div_le_iff₀ he).mp hv
  rw [div_mul_eq_mul_div, le_div_iff₀ hl, mul_comm (speed p n)] at hh
  refine le_trans ?_ (exp_le_exp.mpr hh)
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  rw [grid_size, show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,exp_nat_mul,logN,
    exp_log (by linarith : (0:ℝ)<n)]
  nlinarith [mul_le_mul_of_nonneg_right hn' (sq_nonneg (n:ℝ))]

theorem FixedSize.compare (hf : FixedSize p b) (h : Regime p)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ F : Finset (Point n) → ℝ, (∀ W, 0 ≤ F W) →
      (∑ W ∈ (grid n).powersetCard (b n), fixed (grid n) (b n) W * F W) ≤
        exp (ε*speed p n) * ∑ W ∈ (grid n).powerset, bern (grid n) (p n) W * F W := by
  filter_upwards [hf,h.valid,h.strict,h.grid_cost he] with n hn hp hu hc
  intro F hF
  have hN : (0:ℝ) < (grid n).card := by exact_mod_cast hn.1.trans_le hn.2.1
  have heq : ((grid n).card:ℝ) * p n = b n := by rw [hn.2.2,mul_div_cancel₀ _ hN.ne']
  exact (fixed_domination hp.1 hu heq hn.2.1 F hF).trans (mul_le_mul_of_nonneg_right hc
    (sum_nonneg fun W _ => mul_nonneg (bern_nonneg hp.1.le hu.le _ W) (hF W)))

theorem FixedSize.events (hf : FixedSize p b) (h : Regime p)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ A : Finset (Point n) → Prop, fixedProb (b n) A ≤
      exp (ε*speed p n) * prob (grid n) (p n) A := by
  classical
  filter_upwards [hf.compare h he] with n hn
  intro A
  rw [prob_bern, sum_filter, fixedProb, sum_filter]
  simpa only [mul_ite,mul_one,mul_zero] using hn (fun W => if A W then 1 else 0)
    (fun W => by dsimp only; split <;> norm_num)

theorem FixedSize.avg_upper (hf : FixedSize p b) (h : Regime p)
    {F : (n : ℕ) → Finset (Point n) → ℝ} (hF : ∀ n W, 0 ≤ F n W)
    (hu : UpperRate (speed p) (avg p F) a) : UpperRate (speed p) (fixedAvg b F) a := by
  intro ε he
  have hd : 0 < ε/2 := by positivity
  filter_upwards [hf.compare h hd,hu _ hd] with n hn hh
  refine (hn (F n) (hF n)).trans ((mul_le_mul_of_nonneg_left hh (exp_pos _).le).trans ?_)
  rw [← exp_add]
  exact le_of_eq (congrArg exp (by ring))

theorem FixedSize.restricted (hf : FixedSize p b) (h : Regime p)
    {A : Set ℝ} {q : ℝ} (hu : UpperRate (speed p) (restrictedMoment p k A q) a) :
    UpperRate (speed p) (fixedRestricted b k A q) a :=
  hf.avg_upper h (F := fun n W => U (layer W (k n)) (fun r => (r:ℝ)/k n ∈ A) (q-1))
    (fun _ _ => U_nonneg _ _ _) hu

theorem CountInputs.fixed_lower (H : CountInputs γ) (hg : 0 ≤ γ)
    (hf : FixedSize p b) (h : Regime p) (hx : 0 < x) (hs : γ*x^2 < 1)
    (hk : Tendsto (fun n => (k n : ℝ) / scale p n) atTop (𝓝 x))
    (ha : a < rate γ x) (K : ℝ) :
    ∀ᶠ n in atTop, fixedProb (n := n) (b n) (fun W => (Z W (k n):ℝ) < exp (a*speed p n)) <
      exp (-(K*speed p n)) := by
  filter_upwards [hf.events h zero_lt_one,H.lower_deviation hg h hx hs hk ha (K+1)]
    with n hn hh
  refine lt_of_le_of_lt (hn _) (lt_of_lt_of_eq (mul_lt_mul_of_pos_left hh (exp_pos _)) ?_)
  rw [← exp_add]
  congr 1
  ring

end
end RandomGrid
