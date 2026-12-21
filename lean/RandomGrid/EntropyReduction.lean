import RandomGrid.Normalization
import RandomGrid.TaggedEntropy

/-! Quantitative interface for Lemma 3 and the deterministic conclusion
of (9)-(10). The two remaining estimates refer only to full-grid counts. -/
namespace RandomGrid
open Filter Real Topology Finset Coupling
noncomputable section

def fullCount (k : ℕ → ℕ) (n : ℕ) : ℝ := Z (grid n) (k n)
def fibreSum (k : ℕ → ℕ) (q : ℝ) (n r : ℕ) :=
  overlapSum (grid n) (layer (grid n) (k n)) r q

def cost (γ x q z : ℝ) := q * γ * (x - (1 - q ^ (-(1/3 : ℝ))) * z)^3

def ScanLower (γ : ℝ) (p : ℕ → ℝ) (k : ℕ → ℕ) (x : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, 0 < fullCount k n ∧
    freeLog n (k n) - (γ*x^3 + ε)*speed p n ≤ log (fullCount k n)

def EntropyUpper (γ : ℝ) (p : ℕ → ℝ) (k : ℕ → ℕ) (x q : ℝ) :=
  ∀ (φ r : ℕ → ℕ), StrictMono φ → (∀ i, r i ≤ k (φ i)) →
    ∀ t ∈ Set.Icc (0:ℝ) 1, Tendsto (fun i => (r i:ℝ) / k (φ i)) atTop (𝓝 t) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, 0 < fibreSum k q (φ i) (r i) →
      log (fibreSum k q (φ i) (r i)) ≤ q * freeLog (φ i) (k (φ i)) -
        (q-1) * r i * (log ((grid (φ i)).card:ℝ) - log (k (φ i):ℝ)) -
        (cost γ x q (t*x) - ε) * speed p (φ i)

variable {p : ℕ → ℝ} {k : ℕ → ℕ} {γ x q : ℝ}

theorem ScanLower.weighted (hl : ScanLower γ p k x) (h : Regime p) (hx : 0 < x)
    (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 x)) :
    LowerRate (speed p) (weightedCount p k) (rate γ x) := by
  intro ε he
  have hd : 0 < ε/2 := by positivity
  filter_upwards [hl _ hd,h.valid,h.speed_top.eventually_gt_atTop 0,
    (h.free_log hx hk).eventually_const_lt (sub_lt_self _ hd)] with n hn hp hv hu
  have hh := (lt_div_iff₀ hv).mp hu
  change _ ≤ fullCount k n * (p n)^(k n)
  rw [← Real.le_log_iff_exp_le (mul_pos hn.1 (pow_pos hp.1 _)),
    log_mul hn.1.ne' (pow_pos hp.1 _).ne',log_pow,rate]
  linarith [hn.2]

theorem rank_main_term (h : Regime p) (hx : 0 < x)
    (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 x))
    {φ r : ℕ → ℕ} (hφ : StrictMono φ) {t : ℝ}
    (ht : Tendsto (fun i => (r i:ℝ) / k (φ i)) atTop (𝓝 t)) (q : ℝ) :
    Tendsto (fun i => (q * (freeLog (φ i) (k (φ i)) + k (φ i)*log (p (φ i))) -
      (q-1)*r i*logRatio p k (φ i)) / speed p (φ i)) atTop (𝓝 (q*x-(q-1)*(t*x))) := by
  have hu := ((h.free_log hx hk).comp hφ.tendsto_atTop).const_mul q
  have hv := (ht.mul ((h.main_term hx hk).comp hφ.tendsto_atTop)).const_mul (q-1)
  refine (hu.sub hv).congr' ?_
  filter_upwards [hφ.tendsto_atTop.eventually (h.layer_pos hx hk)] with i hi
  simp only [Function.comp_apply,sub_div,← mul_div_assoc]
  rw [← mul_assoc ((r i:ℝ) / k (φ i)), div_mul_cancel₀ _ hi.ne']
  ring

theorem EntropyUpper.ranks (hu : EntropyUpper γ p k x q) (h : Regime p) (hx : 0 < x)
    (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 x)) :
    RankEstimate γ p k x q := by
  intro φ r hφ hr t ht ht' ε he
  have hd : 0 < ε/2 := by positivity
  have hv := (rank_main_term h hx hk hφ ht' q).eventually_lt_const (lt_add_of_pos_right _ hd)
  filter_upwards [hu φ r hφ hr t ht ht' _ hd, hv, hφ.tendsto_atTop.eventually h.valid,
    hφ.tendsto_atTop.eventually (log_ratio_expand h hx hk),
    (h.speed_top.comp hφ.tendsto_atTop).eventually_gt_atTop 0] with i hh hm hp hl hs
  have hv' : 0 < speed p (φ i) := hs
  have ha := (div_lt_iff₀ hv').mp hm
  rw [hl] at ha
  let u := q * (k (φ i):ℝ) - (q-1) * (r i:ℝ)
  change p (φ i) ^ u * fibreSum k q (φ i) (r i) ≤ exp ((Phi γ x q (t*x)+ε) * speed p (φ i))
  rcases lt_or_ge 0 (fibreSum k q (φ i) (r i)) with hz|hz
  · rw [← Real.log_le_iff_le_exp (mul_pos (rpow_pos_of_pos hp.1 _) hz),
      log_mul (rpow_pos_of_pos hp.1 _).ne' hz.ne',log_rpow hp.1]
    specialize hh hz
    unfold cost at hh
    unfold Phi u
    linarith only [ha,hh]
  · exact (mul_nonpos_of_nonneg_of_nonpos (rpow_pos_of_pos hp.1 u).le hz).trans (exp_pos _).le

theorem gridInputs_of_estimates
    (hl : ∀ (p : ℕ → ℝ) (k : ℕ → ℕ) (x : ℝ), Regime p → 0 < x →
      Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 x) → ScanLower γ p k x)
    (hu : ∀ (p : ℕ → ℝ) (k : ℕ → ℕ) (x : ℝ), Regime p → 0 < x →
      Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 x) →
      ∀ q : ℝ, 1 < q → q ≤ 2 → EntropyUpper γ p k x q) : GridInputs γ :=
  ⟨fun p k x h hx hk => (hl p k x h hx hk).weighted h hx hk,
   fun p k x h hx hk q hq hq' => (hu p k x h hx hk q hq hq').ranks h hx hk⟩

end
end RandomGrid
