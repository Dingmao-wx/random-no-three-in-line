import ExponentialTail

namespace Conditioning
open Finset Filter Topology

noncomputable def logStart (N : ℕ) := ⌈Real.log N ^ 2⌉₊
noncomputable def logEnd (N : ℕ) (μ : ℝ) := ⌈(μ+1)*Real.log N ^ 3⌉₊

variable {N m : ℕ} {μ u C : ℝ}

theorem log_order (h : 1 ≤ Real.log N) (hm : 0 ≤ μ) :
    1 ≤ logStart N ∧ logStart N ≤ logEnd N μ ∧ μ ≤ (logEnd N μ : ℝ) := by
  have h2 : 1 ≤ Real.log N ^ 2 := one_le_pow₀ h
  have h3 : 1 ≤ Real.log N ^ 3 := one_le_pow₀ h
  have hb : μ+1 ≤ (μ+1)*Real.log N ^ 3 :=
    le_mul_of_one_le_right (by linarith) h3
  refine ⟨?_,Nat.ceil_mono ?_,le_trans (by linarith : μ ≤ (μ+1)*Real.log N ^ 3) (Nat.le_ceil _)⟩
  · exact_mod_cast (h2.trans (Nat.le_ceil _))
  · exact (pow_le_pow_right₀ h (by decide : 2 ≤ 3)).trans
      (le_mul_of_one_le_left (by linarith) (by linarith))

theorem log_end_bound (h : 1 ≤ Real.log N) (hu : 0 < u) (hm : u ≤ μ) :
    (logEnd N μ : ℝ) ≤ (1+2/u) * Real.log N ^ 3 * μ := by
  have hm' := hu.trans_le hm
  have h3 : 1 ≤ Real.log N ^ 3 := one_le_pow₀ h
  have ha := Nat.ceil_lt_add_one (show 0 ≤ (μ+1)*Real.log N ^ 3 by
    exact mul_nonneg (by positivity) (by linarith))
  have hb : μ+2 ≤ (1+2/u)*μ := by
    have he := div_mul_cancel₀ (2 : ℝ) hu.ne'
    linarith [mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2/u)]
  unfold logEnd
  linarith [mul_le_mul_of_nonneg_right hb (by linarith : 0 ≤ Real.log N ^ 3)]

theorem log_cost_bound (h : 4 ≤ Real.log N) (hn : 1 ≤ N) (hm : m ≤ N) :
    Real.sqrt m * Real.exp (-(logStart N : ℝ)/2) ≤ Real.exp (-Real.log N) := by
  have hn' : 1 ≤ (N : ℝ) := by exact_mod_cast hn
  have hs : Real.sqrt m ≤ Real.exp (Real.log N) := by
    rw [Real.exp_log (by linarith : (0 : ℝ) < N)]
    exact Real.sqrt_le_iff.mpr ⟨by positivity,
      (show (m : ℝ) ≤ N by exact_mod_cast hm).trans (by nlinarith)⟩
  refine le_trans (mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le) ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  unfold logStart
  nlinarith [Nat.le_ceil (Real.log N ^ 2)]

theorem log_far_bound (hc : 1 ≤ C) (hu : 0 < u) (hm : u ≤ μ)
    (hn : 1 ≤ N) (hsize : m ≤ N)
    (h : 4*C ≤ Real.log N) (h' : Real.log (1+2/u) ≤ Real.log N) :
    μ + C*μ*Real.log (1+2*m/μ) + (logStart N : ℝ)/2 ≤ (logEnd N μ : ℝ) := by
  have hn' : 1 ≤ (N : ℝ) := by exact_mod_cast hn
  have hsize' : (m : ℝ) ≤ N := by exact_mod_cast hsize
  have hp := hu.trans_le hm
  have hC : 0 < C := by linarith
  have hL : 1 ≤ Real.log N := by linarith
  have hl : Real.log (1+2*m/μ) ≤ 2*Real.log N := by
    have hratio : 2*m/μ ≤ 2*N/u := div_le_div₀ (by positivity) (by linarith) hu hm
    have ht : 1+2*m/μ ≤ (N : ℝ)*(1+2/u) := by
      rw [mul_add,mul_one,← mul_div_assoc,mul_comm (N : ℝ) 2]
      linarith
    have hlog := Real.log_le_log (by positivity) ht
    rw [Real.log_mul (by linarith : (N : ℝ) ≠ 0) (by positivity)] at hlog
    linarith
  have h2 : 1 ≤ Real.log N ^ 2 := one_le_pow₀ hL
  have h3 := pow_le_pow_right₀ hL (by decide : 2 ≤ 3)
  have mid : 1+C*Real.log (1+2*m/μ) ≤ Real.log N ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_left hl hC.le,
      mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ Real.log N)]
  unfold logStart logEnd
  linarith [mul_le_mul_of_nonneg_left mid hp.le, Nat.ceil_lt_add_one (sq_nonneg (Real.log N)),
    Nat.le_ceil ((μ+1)*Real.log N ^ 3)]

section Multiplicities
variable {α : Type*} [DecidableEq α] (H : Finset (Finset α))
variable {v d : Finset α} {p w : ℝ}

/-- Keep the edge index, even when two edges induce the same residual. -/
def indexedIncident (v d : Finset α) (x : α) :=
  H.filter fun f => (f \ d) ⊆ available H v d ∧ 2 ≤ (f \ d).card ∧ x ∈ f \ d

noncomputable def indexedRisk (v d : Finset α) (x : α) (w : ℝ) :=
  w + ∑ f ∈ indexedIncident H v d x, w^((f \ d).card-1)

noncomputable def indexedPeak (v : Finset α) (hv : v.Nonempty) (w : ℝ) (d : Finset α) :=
  v.sup' hv fun x => indexedRisk H v d x w

noncomputable def indexedTail (v : Finset α) (hv : v.Nonempty) (p μ : ℝ) :=
  tailMass v (bernWeight v p)
    (deviation (activity H v (p/(1-p))) (indexedPeak H v hv (p/(1-p))) μ)

theorem risk_le_indexed (hw : 0 ≤ w) (x : α) :
    siteRisk H v d x w ≤ indexedRisk H v d x w := by
  unfold siteRisk indexedRisk
  apply add_le_add le_rfl
  let W := fun (f g : Finset α) => if f = g \ d then w^((g \ d).card-1) else 0
  have h1 : ∀ f ∈ incident H v d x,
      w^(f.erase x).card ≤ ∑ g ∈ indexedIncident H v d x, W f g := by
    intro f hf
    obtain ⟨hc,hx⟩ := mem_filter.mp hf
    have hs := conflict_size H hc
    obtain ⟨hg,_,sub,_⟩ := mem_filter.mp hc
    obtain ⟨g,hgmem,eq⟩ := mem_image.mp hg
    subst f
    have hm : g ∈ indexedIncident H v d x := mem_filter.mpr ⟨hgmem,sub,hs,hx⟩
    have hh := single_le_sum (f := W (g \ d))
      (fun a _ => by unfold W; split_ifs <;> positivity) hm
    simpa [W,card_erase_of_mem hx] using hh
  refine (sum_le_sum h1).trans ?_
  rw [sum_comm]
  apply sum_le_sum
  intro g _
  unfold W
  rw [sum_ite_eq']
  split_ifs <;> first | exact le_rfl | positivity

theorem peak_le_indexed (hv : v.Nonempty) (hw : 0 ≤ w) :
    peak H v hv w d ≤ indexedPeak H v hv w d := by
  apply sup'_le
  intro x hx
  exact (risk_le_indexed H hw x).trans (le_sup' (fun y => indexedRisk H v d y w) hx)

theorem ordinary_le_indexed (hv : v.Nonempty) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hm : 0 ≤ μ) (z : ℝ) :
    ordinaryTail H v hv p μ z ≤ indexedTail H v hv p μ z := by
  have h := sub_nonneg.mpr hp'
  unfold ordinaryTail indexedTail tailMass
  apply sum_le_sum
  intro a _
  have hn : 0 ≤ bernWeight v p a := by unfold bernWeight; positivity
  have le := mul_le_mul_of_nonneg_left
    (peak_le_indexed H (d := a) hv (div_nonneg hp h)) hm
  unfold deviation
  split_ifs <;> linarith

end Multiplicities

section Limits
variable {ι : Type*} {l : Filter ι} {β : ι → Type*} [∀ n, DecidableEq (β n)]
    (G : ∀ n, Finset (Finset (β n))) (V : ∀ n, Finset (β n))
    (hv : ∀ n, (V n).Nonempty) (m K : ι → ℕ) (r : ℕ) (P M D : ι → ℝ)

def CountCoreLimit (l : Filter ι) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in l, ∀ i ≤ K n,
    0 < levelProb (G n) (V n) (m n) i ∧
    |levelProb (G n) (V n) (m n) i / poissonMass (M n) i - 1| < ε ∧
    (∑ d ∈ voidSets (G n) (V n) (m n-i),
      |atom (G n) (V n) (m n-i) i d / levelProb (G n) (V n) (m n) i -
        1 / ((voidSets (G n) (V n) (m n-i)).card : ℝ)|) < ε

def IndexedData (u B : ℝ) (l : Filter ι) : Prop :=
  ∀ᶠ n in l, Center (V n) (P n) (m n) ∧
    (∀ f ∈ G n, f.card ≤ r) ∧ u ≤ M n ∧ (K n : ℝ) ≤ B*M n ∧ 0 ≤ D n ∧
    ∀ h : ℕ, logStart (V n).card ≤ h → h ≤ logEnd (V n).card (M n) →
      indexedTail (G n) (V n) (hv n) (P n) (M n) (D n*h) ≤ Real.exp (-(h : ℝ))

/-- For the fixed-size count and core laws the original width and
fourth-power hypotheses can be relaxed. -/
theorem log_window_limit {u B : ℝ} (hu : 0 < u)
    (growth : Tendsto (fun n => (V n).card) l atTop)
    (sparse : ∀ᶠ n in l, P n ≤ 1/2)
    (data : IndexedData G V hv m K r P M D u B l)
    (width : Tendsto (fun n => M n ^ 2 / m n) l (𝓝 0))
    (small : Tendsto (fun n => D n * Real.log (V n).card ^ 3) l (𝓝 0)) :
    CountCoreLimit G V m K M l := by
  have hL : Tendsto (fun n => Real.log (V n).card) l atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp growth)
  unfold IndexedData at data
  refine centered_limit G V hv m K (fun n => logStart (V n).card)
    (fun n => logEnd (V n).card (M n)) r P M D (B := B) hu ?_ width ?_ ?_ ?_ ?_
  · filter_upwards [data,sparse,hL.eventually (eventually_ge_atTop 1)] with n h hp h1
    obtain ⟨c,rk,hm,hk,hd,tail⟩ := h
    have hμ := hu.trans_le hm
    obtain ⟨ha,hb,_⟩ := log_order h1 hμ.le
    exact ⟨c,hp,rk,hm,hk,ha,hb,hd,fun j a b =>
      (ordinary_le_indexed (G n) (hv n) c.pos.le c.lt.le hμ.le _).trans (tail j a b)⟩
  · have h := small.const_mul 2
    rw [mul_zero] at h
    refine squeeze_zero' ?_ ?_ h
    · filter_upwards [data] with n h
      exact mul_nonneg h.2.2.2.2.1 (Nat.cast_nonneg _)
    · filter_upwards [data,hL.eventually (eventually_ge_atTop 1)] with n h hl
      have hd := h.2.2.2.2.1
      have h2 : 1 ≤ Real.log (V n).card ^ 2 := one_le_pow₀ hl
      have h3 := pow_le_pow_right₀ hl (by decide : 2 ≤ 3)
      have bound : (logStart (V n).card : ℝ) ≤ 2*Real.log (V n).card ^ 3 := by
        unfold logStart
        linarith [Nat.ceil_lt_add_one (sq_nonneg (Real.log (V n).card))]
      linarith [mul_le_mul_of_nonneg_left bound hd]
  · have h := small.const_mul (1+2/u)
    rw [mul_zero] at h
    refine squeeze_zero' ?_ ?_ h
    · filter_upwards [data] with n h
      exact div_nonneg (mul_nonneg h.2.2.2.2.1 (Nat.cast_nonneg _)) (hu.trans_le h.2.2.1).le
    · filter_upwards [data,hL.eventually (eventually_ge_atTop 1)] with n h hl
      apply (div_le_iff₀ (hu.trans_le h.2.2.1)).mpr
      linarith [mul_le_mul_of_nonneg_left (log_end_bound hl hu h.2.2.1) h.2.2.2.2.1]
  · have h := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hL)
    refine squeeze_zero' ?_ ?_ h
    · exact Eventually.of_forall (fun n => by positivity)
    filter_upwards [data,hL.eventually (eventually_ge_atTop 4)] with n hn hl
    exact log_cost_bound hl (card_pos.mpr (hv n)) hn.1.mean_le
  · intro C hc
    filter_upwards [data,hL.eventually (eventually_ge_atTop (4*C)),
      hL.eventually (eventually_ge_atTop (Real.log (1+2/u)))] with n h h1 h2
    exact log_far_bound hc hu h.2.2.1 (card_pos.mpr (hv n)) h.1.mean_le h1 h2

theorem manuscript_limit {u B : ℝ} (hu : 0 < u)
    (growth : Tendsto (fun n => (V n).card) l atTop)
    (sparse : Tendsto P l (𝓝 0))
    (data : IndexedData G V hv m K r P M D u B l)
    (width : Tendsto (fun n => (logEnd (V n).card (M n) : ℝ)^2 / m n) l (𝓝 0))
    (small : Tendsto (fun n => D n * Real.log (V n).card ^ 4) l (𝓝 0)) :
    CountCoreLimit G V m K M l := by
  have hL : Tendsto (fun n => Real.log (V n).card) l atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp growth)
  refine log_window_limit G V hv m K r P M D hu growth
    (sparse.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))) data ?_ ?_
  · refine squeeze_zero' ?_ ?_ width
    · exact Eventually.of_forall (fun n => by positivity)
    · unfold IndexedData at data
      filter_upwards [data,hL.eventually (eventually_ge_atTop 1)] with n h hl
      have hm := (hu.trans_le h.2.2.1).le
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ hm (log_order hl hm).2.2 2) (Nat.cast_nonneg _)
  · unfold IndexedData at data
    refine squeeze_zero' ?_ ?_ small
    · filter_upwards [data,hL.eventually (eventually_ge_atTop 1)] with n h hl
      exact mul_nonneg h.2.2.2.2.1 (pow_nonneg (by linarith) _)
    · filter_upwards [data,hL.eventually (eventually_ge_atTop 1)] with n h hl
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by decide : 3 ≤ 4))
        h.2.2.2.2.1

end Limits

end Conditioning
