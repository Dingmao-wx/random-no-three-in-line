import RandomGrid.EdgeLine

/-! Low and high parts of the risk sum. Only directions of height at
most ceil((log n)^8) contribute to Y. -/
namespace RandomGrid.Scan.Params
open Real Finset
noncomputable section
open scoped Classical
variable {n : ℕ} {c : Params n} {s : State n} {x : Point n}

def cutoff (n : ℕ) := ⌈logN n^8⌉₊
def nearSites (x : Point n) := univ.filter (fun j => x ≠ j ∧ ht (joinDir x j) ≤ cutoff n)
def highPairs (x : Point n) := (pairs x).filter (fun e => cutoff n < ht (joinDir x e.1))
def I (x : Point n) (s : State n) := ∑ e ∈ highPairs x, paid s e
def Y (c : Params n) (x : Point n) (s : State n) :=
  ∑ j ∈ nearSites x, c.limit (joinDir x j) x * hit s j

theorem Reached.split_history (hs : c.Reached s) (x : Point n) :
    history s x ≤ c.Y x s + I x s := by
  have h : highPairs x ⊆ pairs x := filter_subset _ _
  unfold history Y I
  rw [← sum_sdiff h]
  refine add_le_add (hs.rows_le (sdiff_subset (t := highPairs x)) _ ?_) le_rfl
  intro e he
  obtain ⟨ha,hb⟩ := mem_sdiff.mp he
  refine mem_filter.mpr ⟨mem_univ _,(in_pairs ha).ne.2.1,le_of_not_gt ?_⟩
  exact fun hh => hb (mem_filter.mpr ⟨ha,hh⟩)

theorem Tuning.cut_bounds (h : c.Tuning) :
    0 < cutoff n ∧ (cutoff n:ℝ) ≤ 2*logN n^8 ∧ (cutoff n:ℝ) ≤ logN n^12 := by
  have hp := h.log_pos
  have hl : 1 ≤ logN n := by linarith [h.large]
  have hh := ceil_twice (one_le_pow₀ (n := 8) hl)
  refine ⟨Nat.ceil_pos.mpr (by positivity),hh,hh.trans ?_⟩
  have hv : 2 ≤ logN n^4 :=
    (show 2 ≤ logN n by linarith [h.large]).trans (le_self_pow₀ hl (by decide))
  linarith [mul_le_mul_of_nonneg_right hv (pow_nonneg hp.le 8)]

theorem Tuning.short_limit (h : c.Tuning) (x : Point n) (d : Dir n) (hd : ht d ≤ cutoff n) :
    c.limit d x ≤ 6/(ht d:ℝ) := by
  have hp := ht_pos d
  have he : (ht d:ℝ) ≤ logN n^12 := (Nat.cast_le.mpr hd).trans h.cut_bounds.2.2
  have hu := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) (by positivity) he
  refine (h.limit_height d x).trans ?_
  rw [show 6/(ht d:ℝ) = 2*(1/(ht d:ℝ)+2/(ht d:ℝ)) by ring]
  linarith

theorem weighted_short {a b H : ℝ} (ha : a ≤ 6/H) (hb : b ≤ 1/H)
    (hn : 0 ≤ b) (hp : 0 ≤ H) : a*b ≤ 6*(1/H^2) :=
  (mul_le_mul ha hb hn (by positivity)).trans_eq (by ring)

theorem Tuning.low_mass (h : c.Tuning) (x : Point n) :
    ∑ j ∈ nearSites x, c.limit (joinDir x j) x * c.u j ≤
      54*(logN (cutoff n)+1) := by
  have hh := c.sum_directions x (nearSites x) (shortDirs n (cutoff n))
    (fun j hj => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2.2⟩)
    (fun d => c.limit d x) (fun d => c.limit_nn d x)
  have hu := mul_le_mul_of_nonneg_left (harmonic_dirs n (cutoff n) h.cut_bounds.1)
    (by norm_num : (0:ℝ) ≤ 6)
  rw [mul_sum] at hu
  refine hh.trans ((sum_le_sum ?_).trans (hu.trans_eq (by ring)))
  intro d hd
  exact weighted_short (h.short_limit x d (mem_filter.mp hd).2) (h.load_height d x)
    (load_nn c.nonneg d x) (Nat.cast_nonneg _)

end
end RandomGrid.Scan.Params
