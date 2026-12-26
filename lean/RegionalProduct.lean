import RegionalStein

/-! Sequential Poisson replacement in disjoint regions, with a common label. -/
namespace Conditioning.Square
open Finset Real Filter Topology RandomGrid RandomGrid.Scan Decouple Stein
noncomputable section
open scoped Classical
variable {n : ℕ} {p c C d μ : ℝ} {x y : Point n}

abbrev Regions (n : ℕ) := List (Finset (Point n))

def countsIn (U : Regions n) (s : Finset (Point n)) :=
  U.map fun R => number (triples n) R s

def poissonProduct (p : ℝ) : Regions n → (List ℕ → ℝ) → ℝ
  | [], f => f []
  | R::U, f => poissonProduct p U (fun t => Stein.mean (regionMean R p) (fun j => f (j::t)))

def vectorGap (p : ℝ) (U : Regions n) {β : Type*} (L : Finset (Point n) → β)
    (h : β → List ℕ → ℝ) :=
  avg p univ (fun s => h (L s) (countsIn U s)) -
    avg p univ (fun s => poissonProduct p U (h (L s)))

theorem tail_invariant {R : Finset (Point n)} {U : Regions n}
    (hu : ∀ B ∈ U, Disjoint R B) :
    Invariant (triples n) R (countsIn U) := by
  intro s x hx hf
  apply List.map_congr_left
  intro B hb
  exact outside_invariant _ _ (hu B hb) s x hx hf

theorem vector_stein (hn : 0 < n) (hc : 0 < c) (hd : c ≤ d) (hC : d ≤ C)
    (hu : d/n ≤ 1/2) {U : Regions n} (hs : U.Pairwise Disjoint)
    {β : Type*} {L : Finset (Point n) → β} (hl : ∀ R ∈ U, Invariant (triples n) R L)
    {h : β → List ℕ → ℝ} (hh : ∀ b t, |h b t| ≤ 1) :
    |vectorGap (d/n) U L h| ≤ U.length * steinRate n c C := by
  induction U generalizing h with
  | nil => simp [vectorGap,countsIn,poissonProduct]
  | cons R U ih =>
    obtain ⟨hr,hs⟩ := List.pairwise_cons.mp hs
    let J := fun s => (L s,countsIn U s)
    let g := fun (z : β × List ℕ) (k : ℕ) => h z.1 (k::z.2)
    let u := fun b t => Stein.mean (regionMean R (d/n)) (fun j => h b (j::t))
    have hj : Invariant (triples n) R J := by
      intro s x hx hf
      exact Prod.ext (hl R (by simp) s x hx hf) (tail_invariant hr s x hx hf)
    have hp := hc.trans_le hd
    have hm : 0 ≤ regionMean R (d/n) := by
      rw [region_mean]
      exact sum_nonneg fun x _ => (siteProb_pos x (by positivity) hu).le
    have ha := regional_stein R hn hc hd hC hu hj (h := g) (fun _ _ => hh _ _)
    have hb := ih hs (fun B hB => hl B (List.mem_cons_of_mem _ hB))
      (h := u) (fun _ _ => mean_unit hm (fun _ => hh _ _))
    have he : vectorGap (d/n) (R::U) L h =
        jointGap (triples n) R (d/n) (regionMean R (d/n)) J g + vectorGap (d/n) U L u := by
      simp only [vectorGap,jointGap,J,g,u,poissonProduct,countsIn,List.map_cons,sub_add_sub_cancel]
    rw [he,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm (_ * steinRate ..)]
    exact (abs_add_le _ _).trans (add_le_add ha hb)

theorem core_vector (hn : 0 < n) (hc : 0 < c) (hd : c ≤ d) (hC : d ≤ C)
    (hu : d/n ≤ 1/2) {U : Regions n} (hs : U.Pairwise Disjoint)
    {h : Finset (Point n) → List ℕ → ℝ} (hh : ∀ b t, |h b t| ≤ 1) :
    |vectorGap (d/n) U (core (triples n)) h| ≤ U.length * steinRate n c C :=
  vector_stein hn hc hd hC hu hs (fun _ _ => core_invariant _ _) hh

theorem uniform_core_vector (hc : 0 < c) (C : ℝ) (s : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ d ∈ Set.Icc c C, ∀ U : Regions n, U.Pairwise Disjoint →
      U.length ≤ s → ∀ h : Finset (Point n) → List ℕ → ℝ, (∀ b t, |h b t| ≤ 1) →
      |vectorGap (d/n) U (core (triples n)) h| < ε := by
  have ht : Tendsto (fun n : ℕ => C/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ha := (stein_rate_zero hc C).const_mul (s:ℝ)
  rw [mul_zero] at ha
  filter_upwards [eventually_gt_atTop 0,ht.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num),
    ha.eventually_lt_const he] with n hn hu hr d hd U hs hl h hh
  refine (core_vector hn hc hd.1 hd.2 ((div_le_div_of_nonneg_right hd.2
    (Nat.cast_nonneg n)).trans hu.le) hs hh).trans_lt ?_
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl)
    (by unfold steinRate; positivity : 0 ≤ steinRate n c C)).trans_lt hr

end
end Conditioning.Square
