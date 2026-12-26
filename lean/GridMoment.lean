import IsolationBounds
import RandomGrid.JoinDirection
import RandomGrid.HeightSum

namespace Conditioning.Square
open Finset RandomGrid RandomGrid.Scan
open scoped Classical
variable {n : ℕ}

noncomputable def blockAt (x : Point n) (d : Dir n) := (Scan.through d x).erase x

theorem direction_rep (x : Point n) (L : Finset (Point n)) (hl : L ∈ linesAt x) :
    ∃ d : Dir n, blockAt x d = L := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hl
  refine ⟨joinDir x y,?_⟩
  ext z
  rw [blockAt,mem_erase,mem_through,on_line,eq_comm (a := key (joinDir x y) z),
    key_iff_collinear (mem_erase.mp hy).1.symm (joined x y)]

theorem block_length (x : Point n) (d : Dir n) :
    ((blockAt x d).card:ℝ) ≤ (n:ℝ) / ht d := by
  cases d with
  | none =>
    have hi : Set.InjOn (fun y : Point n => y.1) ↑(Scan.through none x) := by
      intro y hy z hz h
      have he := (mem_through.mp hy).trans (mem_through.mp hz).symm
      change (y.2.val:ℤ) = z.2.val at he
      exact Prod.ext h (Fin.ext (by omega))
    have hc : (Scan.through none x).card ≤ n := by
      simpa using card_le_card_of_injOn (fun y : Point n => y.1) (t := univ)
        (fun _ _ => mem_univ _) hi
    simp only [ht,Nat.cast_one,div_one]
    exact_mod_cast (card_le_card (erase_subset x (Scan.through none x))).trans hc
  | some a =>
    have hc : (Scan.through (some a) x).card ≤ n / ht (some a) + 1 :=
      PrimitiveLine.point_cap n {a.val with level := a.val.value x}
    have he : (blockAt x (some a)).card + 1 = (Scan.through (some a) x).card :=
      card_erase_add_one (mem_through.mpr rfl)
    exact le_trans (Nat.cast_le.mpr (Nat.le_of_succ_le_succ (he.trans_le hc))) Nat.cast_div_le

theorem squares_bound (H N : ℕ) (hn : H ≤ N) :
    (∑ h ∈ Icc (H+1) N, 1/(h:ℝ)^2) ≤ 2/((H:ℝ)+1) := by
  let f := fun h : ℕ => -(2:ℝ)/h
  rw [← Nat.Ico_succ_right]
  calc
    _ ≤ ∑ h ∈ Ico (H+1) (N+1), (f (h+1) - f h) := by
      apply sum_le_sum
      intro h hh
      have hp : (1:ℝ) ≤ h := by
        exact_mod_cast (show 1 ≤ h from le_trans (Nat.succ_pos H) (mem_Ico.mp hh).1)
      have h0 : (0:ℝ) < h := by linarith
      unfold f
      push_cast
      field_simp
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    _ = f (N+1) - f (H+1) := sum_Ico_sub f (by omega)
    _ ≤ 2/((H:ℝ)+1) := by
      unfold f
      have h : -(2:ℝ)/↑(N+1 : ℕ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
      rw [Nat.cast_add H,Nat.cast_one,neg_div ((H:ℝ)+1) (2:ℝ)]
      linarith

noncomputable def tall (n H : ℕ) := (univ : Finset (Dir n)).filter fun d => H < ht d

theorem direction_tail (hn : 0 < n) (H : ℕ) :
    (∑ d ∈ tall n H, 1/(ht d:ℝ)^3) ≤ 18/((H:ℝ)+1) := by
  by_cases hH : H ≤ n
  case neg =>
    have he : tall n H = ∅ := by
      ext d
      simp [tall,not_lt.mpr ((ht_le hn d).trans (le_of_not_ge hH))]
    rw [he,sum_empty]
    positivity
  have hm : ∀ d ∈ tall n H, ht d ∈ Icc (H+1) n :=
    fun d hd => mem_Icc.mpr ⟨(mem_filter.mp hd).2,ht_le hn d⟩
  rw [← sum_fiberwise_of_maps_to hm]
  have hu := mul_le_mul_of_nonneg_left (squares_bound H n hH) (by norm_num : (0:ℝ) ≤ 9)
  rw [mul_sum] at hu
  refine le_trans (sum_le_sum ?_) (hu.trans_eq (by ring))
  intro h hh
  have hp : 0 < h := le_trans (Nat.succ_pos H) (mem_Icc.mp hh).1
  have heq : (tall n H).filter (fun d => ht d = h) = shell n h := by
    ext d
    simp only [tall,shell,mem_filter,mem_univ,true_and]
    exact ⟨And.right,fun e => ⟨e.symm ▸ (show H < h from (mem_Icc.mp hh).1),e⟩⟩
  rw [heq]
  have he : (∑ d ∈ shell n h, 1/(ht d:ℝ)^3) = ∑ _d ∈ shell n h, 1/(h:ℝ)^3 :=
    sum_congr rfl (fun d hd => by rw [(mem_filter.mp hd).2])
  rw [he,sum_const,nsmul_eq_mul]
  have hc : ((shell n h).card:ℝ) ≤ 9*h := by exact_mod_cast shell_card n h
  refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 1/(h:ℝ)^3)).trans_eq ?_
  field_simp
  ring

theorem direction_cubes (hn : 0 < n) : (∑ d : Dir n, 1/(ht d:ℝ)^3) ≤ 18 := by
  have he : tall n 0 = univ := by ext d; simp [tall,ht_pos d]
  simpa [he] using direction_tail hn 0

theorem moment_transfer (x : Point n) (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k) :
    (∑ L ∈ linesAt x, g L.card) ≤ ∑ d : Dir n, g (blockAt x d).card := by
  let idx := fun L : Finset (Point n) =>
    if h : L ∈ linesAt x then (direction_rep x L h).choose else none
  have he (L : Finset (Point n)) (hl : L ∈ linesAt x) : blockAt x (idx L) = L := by
    simp only [idx,dif_pos hl]
    exact (direction_rep x L hl).choose_spec
  have hi : Set.InjOn idx ↑(linesAt x) := by
    intro L hl K hk h
    rw [← he L hl,← he K hk,h]
  calc
    _ = ∑ d ∈ (linesAt x).image idx, g (blockAt x d).card := by
      rw [sum_image hi]
      exact sum_congr rfl fun L hl => by rw [he L hl]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => hg _)

theorem grid_third (x : Point n) : thirdMoment x ≤ 18 * (n:ℝ)^3 := by
  have hn := Nat.zero_lt_of_lt x.1.isLt
  refine (moment_transfer x (fun k => (k:ℝ)^3) (fun k => by positivity)).trans ?_
  have h := mul_le_mul_of_nonneg_right (direction_cubes hn) (show 0 ≤ (n:ℝ)^3 by positivity)
  rw [sum_mul] at h
  refine le_trans (sum_le_sum ?_) h
  intro d _
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (block_length x d) 3).trans_eq ?_
  rw [div_pow,one_div,div_eq_mul_inv,mul_comm]

theorem grid_upper (hn : 0 < n) {c : ℝ} (hc : 0 ≤ c) (hu : c/n ≤ 1/2) :
    isolateMass n (c/n) ≤ Real.exp (12*c^3) * degreeSum n (c/n) := by
  have h := scaled_upper hn hc hu (C := 18) grid_third
  rwa [show (2/3:ℝ)*c^3*18 = 12*c^3 by ring] at h

theorem grid_tail (x : Point n) (H : ℕ) :
    (∑ d ∈ tall n H, ((blockAt x d).card:ℝ)^3) ≤ 18/((H:ℝ)+1) * (n:ℝ)^3 := by
  have hn := Nat.zero_lt_of_lt x.1.isLt
  have h := mul_le_mul_of_nonneg_right (direction_tail hn H) (show 0 ≤ (n:ℝ)^3 by positivity)
  rw [sum_mul] at h
  refine le_trans (sum_le_sum ?_) h
  intro d _
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (block_length x d) 3).trans_eq ?_
  rw [div_pow,one_div,div_eq_mul_inv,mul_comm]

theorem grid_second (x : Point n) :
    (∑ L ∈ linesAt x, (L.card:ℝ)^2) ≤ 9*(logN n+1)*(n:ℝ)^2 := by
  have hn := Nat.zero_lt_of_lt x.1.isLt
  refine (moment_transfer x (fun k => (k:ℝ)^2) (fun k => by positivity)).trans ?_
  have h := mul_le_mul_of_nonneg_right (harmonic_dirs n n hn) (sq_nonneg (n:ℝ))
  rw [full_short hn,sum_mul] at h
  refine le_trans (sum_le_sum ?_) h
  intro d _
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (block_length x d) 2).trans_eq ?_
  rw [div_pow,one_div,div_eq_mul_inv,mul_comm]

theorem block_abs {ι : Type*} (F : Finset ι) (m : ι → ℕ) {p : ℝ}
    (hp : 0 ≤ p) (hu : p ≤ 1/2) :
    |Real.log (∏ i ∈ F, factor p (m i)) + p^2 * (∑ i ∈ F, ((m i).choose 2 : ℝ))| ≤
      (2/3)*p^3*(∑ i ∈ F, (m i : ℝ)^3) := by
  have h := block_error F m hp hu
  have hm : (∑ i ∈ F, (m i:ℝ)) ≤ ∑ i ∈ F, (m i:ℝ)^3 := by
    apply sum_le_sum
    intro i _
    exact_mod_cast (Nat.le_self_pow (by decide : 3 ≠ 0) (m i))
  refine abs_le.mpr ⟨?_,h.2⟩
  rw [← neg_mul,← neg_mul]
  exact (mul_le_mul_of_nonpos_left hm (by rw [neg_mul]; exact neg_nonpos.mpr (by positivity))).trans h.1

theorem tail_log (x : Point n) (H : ℕ) {c : ℝ} (hc : 0 ≤ c) (hu : c/n ≤ 1/2) :
    |Real.log (∏ d ∈ tall n H, factor (c/n) (blockAt x d).card) +
      (c/n)^2 * (∑ d ∈ tall n H, ((blockAt x d).card.choose 2 : ℝ))| ≤
        12*c^3/((H:ℝ)+1) := by
  have hn := Nat.zero_lt_of_lt x.1.isLt
  have hn' : 0 < (n:ℝ) := by positivity
  have he : 12*c^3/((H:ℝ)+1) = (2/3)*(c/n)^3*(18/((H:ℝ)+1)*(n:ℝ)^3) := by
    field_simp
    ring
  rw [he]
  exact (block_abs (tall n H) (fun d => (blockAt x d).card)
    (div_nonneg hc hn'.le) hu).trans
      (mul_le_mul_of_nonneg_left (grid_tail x H) (by positivity))

end Conditioning.Square
