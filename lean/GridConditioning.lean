import LogWindow
import RandomGrid.Basic
import Mathlib.Data.Fintype.Prod

namespace Conditioning.Square
open Finset RandomGrid Filter Topology

noncomputable def triples (n : ℕ) : Finset (Finset (Point n)) := by
  classical
  exact (univ.powersetCard 3).filter (fun f => ¬ RandomGrid.Legal f)

variable {n : ℕ}

open scoped Classical in
theorem triple_rank (f : Finset (Point n)) (hf : f ∈ triples n) : f.card ≤ 3 :=
  (mem_powersetCard.mp (mem_filter.mp hf).1).2.le

theorem legal_iff (s : Finset (Point n)) :
    Conditioning.Legal (triples n) s ↔ RandomGrid.Legal s := by
  classical
  constructor
  · intro h x hx y hy z hz hxy hyz hxz hn
    let f : Finset (Point n) := {x,y,z}
    have hc : f.card = 3 := by simp [f,hxy,hyz,hxz]
    have hf : f ∈ triples n := by
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hc⟩,?_⟩
      intro ok
      exact ok x (by simp [f]) y (by simp [f]) z (by simp [f]) hxy hyz hxz hn
    exact h f hf (insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz)))
  · intro ok f hf hs
    exact (mem_filter.mp hf).2 (ok.subset hs)

theorem maximum_iff (s a : Finset (Point n)) :
    Best (triples n) s a ↔ a ⊆ s ∧ RandomGrid.Legal a ∧ a.card = M s := by
  constructor
  · rintro ⟨ha,h,mx⟩
    have hl := (legal_iff a).mp h
    obtain ⟨b,hb,hb',eq⟩ := maximum_attained s
    exact ⟨ha,hl,le_antisymm (RandomGrid.le_maximum ha hl)
      (eq ▸ mx b hb ((legal_iff b).mpr hb'))⟩
  · rintro ⟨ha,h,eq⟩
    refine ⟨ha,(legal_iff a).mpr h,?_⟩
    intro b hb ok
    rw [eq]
    exact RandomGrid.le_maximum hb ((legal_iff b).mp ok)

theorem grid_maximum (s : Finset (Point n)) :
    M s = M (core (triples n) s) + (iso (triples n) s).card := by
  obtain ⟨a,ha,hl,eq⟩ := maximum_attained s
  obtain ⟨h,he⟩ := best_size (triples n) ((maximum_iff s a).mpr ⟨ha,hl,eq⟩)
  rw [((maximum_iff _ _).mp h).2.2,eq] at he
  exact he

def board (n : ℕ) : Finset (Point (n+1)) := univ

theorem board_pos (n : ℕ) : (board n).Nonempty :=
  ⟨(0,0),mem_univ _⟩

theorem board_card (n : ℕ) : (board n).card = (n+1)^2 := by
  simp [board,Point,Fintype.card_prod,pow_two]

theorem board_growth : Tendsto (fun n => (board n).card) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop k] with n hn
  rw [board_card]
  nlinarith

noncomputable def rate (n : ℕ) : ℝ := 1 / (↑(n+1 : ℕ) : ℝ)

theorem board_center (h : 1 ≤ n) :
    Center (board n) (rate n) (n+1) ∧ rate n ≤ 1/2 := by
  have hn : 2 ≤ (↑(n+1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n+1 by omega)
  have hp : rate n ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hn
  refine ⟨⟨by unfold rate; positivity,by linarith,?_,by omega⟩,hp⟩
  rw [board_card,Nat.cast_pow,rate]
  field_simp
  ring

/-- Sample one board side's worth of points. The grid-specific
deviation tail and isolate-parameter bounds are explicit hypotheses. -/
theorem grid_limit (K : ℕ → ℕ) (μ δ : ℕ → ℝ) {u B : ℝ} (hu : 0 < u)
    (data : ∀ᶠ n in atTop, u ≤ μ n ∧ (K n : ℝ) ≤ B*μ n ∧ 0 ≤ δ n ∧
      ∀ h : ℕ, logStart ((n+1)^2) ≤ h → h ≤ logEnd ((n+1)^2) (μ n) →
        indexedTail (triples (n+1)) (board n) (board_pos n) (rate n) (μ n) (δ n*h)
          ≤ Real.exp (-(h : ℝ)))
    (width : Tendsto (fun n => μ n ^ 2 / (↑(n+1 : ℕ) : ℝ)) atTop (𝓝 0))
    (small : Tendsto (fun n => δ n * Real.log (↑((n+1)^2 : ℕ) : ℝ) ^ 3) atTop (𝓝 0)) :
    CountCoreLimit (fun n => triples (n+1)) board (fun n => n+1) K μ atTop := by
  refine log_window_limit (fun n => triples (n+1)) board board_pos (fun n => n+1)
    K 3 rate μ δ (B := B) hu board_growth ?_ ?_ width ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact (board_center hn).2
  · unfold IndexedData
    filter_upwards [data,eventually_ge_atTop 1] with n h hn
    obtain ⟨hm,hk,hd,ht⟩ := h
    refine ⟨(board_center hn).1,triple_rank,hm,hk,hd,?_⟩
    simpa only [board_card] using ht
  · simpa only [board_card] using small

end Conditioning.Square
