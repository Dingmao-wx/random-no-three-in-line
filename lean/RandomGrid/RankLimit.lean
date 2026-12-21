import RandomGrid.RateGap
import RandomGrid.Formula8

/-! Passage from a single term along a converging sequence of ranks
to the restricted sum in (8). All limits are on the original grid scale. -/
namespace RandomGrid
open Filter Real Topology Finset Coupling
noncomputable section

def rankTerm (p : ℕ → ℝ) (k : ℕ → ℕ) (q : ℝ) (n r : ℕ) :=
  p n ^ (q * (k n:ℝ) - (q-1) * (r:ℝ)) *
    overlapSum (grid n) (layer (grid n) (k n)) r q

/-- Deterministic single-rank estimate, parametrized by the limiting
fraction of the layer in the intersection. -/
def RankEstimate (γ : ℝ) (p : ℕ → ℝ) (k : ℕ → ℕ) (x q : ℝ) :=
  ∀ (φ r : ℕ → ℕ), StrictMono φ → (∀ i, r i ≤ k (φ i)) →
    ∀ t ∈ Set.Icc (0:ℝ) 1, Tendsto (fun i => (r i:ℝ) / k (φ i)) atTop (𝓝 t) →
    UpperRate (speed p ∘ φ) (fun i => rankTerm p k q (φ i) (r i)) (Phi γ x q (t*x))

variable {p : ℕ → ℝ} {k : ℕ → ℕ} {γ x q b : ℝ} {A : Set ℝ}

theorem RankEstimate.uniform_bound (hr : RankEstimate γ p k x q) (h : Regime p)
    (hx : 0 < x) (ha : IsClosed A)
    (hb : ∀ z ∈ Set.Icc (0:ℝ) x, z/x ∈ A → Phi γ x q z ≤ b) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ r ∈ ranks (k n) (fun r => (r:ℝ) / k n ∈ A),
      rankTerm p k q n r ≤ exp ((b+ε)*speed p n) := by
  classical
  by_contra hfail
  have hf : ∃ᶠ n in atTop, ∃ r ∈ ranks (k n) (fun r => (r:ℝ) / k n ∈ A),
      exp ((b+ε)*speed p n) < rankTerm p k q n r := by
    intro hh
    apply hfail
    filter_upwards [hh] with n hn
    exact fun r hr' => le_of_not_gt (fun hlt => hn ⟨r,hr',hlt⟩)
  obtain ⟨φ,hφ,hh⟩ := extraction_of_frequently_atTop hf
  choose r hm hd using hh
  have hm' (i : ℕ) := mem_ranks.mp (hm i)
  let u := fun i => (r i:ℝ) / k (φ i)
  have hi : ∀ i, u i ∈ Set.Icc (0:ℝ) 1 ∩ A := by
    intro i
    refine ⟨⟨by unfold u; positivity,?_⟩,(hm' i).2⟩
    unfold u
    by_cases hz : k (φ i) = 0
    · simp [hz]
    have hp : (0:ℝ) < k (φ i) := by exact_mod_cast Nat.pos_of_ne_zero hz
    exact (div_le_one hp).mpr (by exact_mod_cast (hm' i).1)
  obtain ⟨t,ht,ψ,hψ,hu⟩ := (isCompact_Icc.inter_right ha).tendsto_subseq hi
  have ht' : t*x ∈ Set.Icc (0:ℝ) x :=
    ⟨mul_nonneg ht.1.1 hx.le, mul_le_of_le_one_left hx.le ht.1.2⟩
  have hta : t*x / x ∈ A := by rw [mul_div_cancel_right₀ _ hx.ne']; exact ht.2
  have hupper := hr (φ ∘ ψ) (r ∘ ψ) (hφ.comp hψ) (fun i => (hm' (ψ i)).1) t ht.1 hu ε he
  obtain ⟨i,hi',hv⟩ := (hupper.and ((h.speed_top.comp (hφ.comp hψ).tendsto_atTop).eventually_gt_atTop 0)).exists
  exact (not_le.mpr (hd (ψ i))) (hi'.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (add_le_add_right (hb _ ht' hta) ε) hv.le)))

theorem Regime.rank_count (h : Regime p)
    (hk : Tendsto (fun n => (k n : ℝ) / scale p n) atTop (𝓝 x))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, (k n : ℝ)+1 ≤ exp (ε*speed p n) := by
  filter_upwards [h.sparse.eventually_lt_const zero_lt_one,hk.eventually_lt_const
    (lt_add_of_pos_right x zero_lt_one),h.speed_over_log.eventually_ge_atTop (2/ε),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (max 1 (x+2)),
    h.scale_top.eventually_gt_atTop 0,logN_top.eventually_gt_atTop 0] with n hd hr hv hn hm hl
  have hn' : (1:ℝ) < n := (le_max_left _ _).trans_lt hn
  have hn'' : x+2 < (n:ℝ) := (le_max_right _ _).trans_lt hn
  have hmn : scale p n ≤ n := mul_le_of_le_one_right (Nat.cast_nonneg _) (sqrt_le_one.mpr hd.le)
  have hk' : (k n:ℝ) ≤ ((n:ℝ)-1)*n :=
    ((div_lt_iff₀ hm).mp hr).le.trans
      ((mul_le_mul_of_nonneg_right (by linarith : x+1 ≤ (n:ℝ)-1) hm.le).trans
        (mul_le_mul_of_nonneg_left hmn (by linarith)))
  have hh := (div_le_iff₀ he).mp hv
  rw [div_mul_eq_mul_div, le_div_iff₀ hl, mul_comm (speed p n)] at hh
  refine le_trans ?_ (exp_le_exp.mpr hh)
  rw [two_mul,exp_add,logN,exp_log (by linarith : (0:ℝ)<n)]
  linarith

theorem RankEstimate.sum_bound (hr : RankEstimate γ p k x q) (h : Regime p)
    (hx : 0 < x) (hk : Tendsto (fun n => (k n : ℝ) / scale p n) atTop (𝓝 x))
    (ha : IsClosed A) (hb : ∀ z ∈ Set.Icc (0:ℝ) x, z/x ∈ A → Phi γ x q z ≤ b) :
    UpperRate (speed p) (fun n => momentBound n (k n) (p n) (q-1)
      (fun r => (r:ℝ) / k n ∈ A)) b := by
  classical
  intro ε he
  have he' : 0 < ε/2 := by positivity
  filter_upwards [hr.uniform_bound h hx ha hb he',h.rank_count hk he'] with n hu hc
  let S := ranks (k n) (fun r => (r:ℝ) / k n ∈ A)
  have hn : S.card ≤ k n + 1 := by
    unfold S ranks
    exact (card_filter_le _ _).trans_eq (card_range _)
  have hn' : (S.card:ℝ) ≤ exp (ε/2*speed p n) :=
    le_trans (by exact_mod_cast hn : (S.card:ℝ) ≤ (k n:ℝ)+1) hc
  unfold momentBound
  rw [show 1+(q-1)=q by ring]
  refine (sum_le_sum hu).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hn' (exp_pos _).le).trans ?_
  rw [← exp_add]
  exact le_of_eq (congrArg exp (by ring))

end
end RandomGrid
