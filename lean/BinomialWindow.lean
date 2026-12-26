import Partition
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Sqrt

namespace Conditioning
open Finset
variable {α : Type*} {v : Finset α} {p : ℝ} {m k R : ℕ}

/-- The center is an integer mean. -/
structure Center (v : Finset α) (p : ℝ) (m : ℕ) : Prop where
  pos : 0 < p
  lt : p < 1
  mean : (v.card : ℝ)*p = m
  inside : 0 < m

namespace Center
variable (c : Center v p m)
include c

theorem nonneg (j : ℕ) : 0 ≤ sizeMass v p j := by
  have := c.pos
  have := sub_pos.mpr c.lt
  unfold sizeMass
  positivity

omit c in
theorem total : (∑ j ∈ range (v.card+1), sizeMass v p j) = 1 := by
  have h := add_pow p (1-p) v.card
  rw [show p+(1-p) = 1 by ring,one_pow] at h
  rw [h]
  apply sum_congr rfl
  intro j _
  unfold sizeMass
  ring

theorem recurrence (j : ℕ) :
    ((j : ℝ)+1)*(1-p)*sizeMass v p (j+1) =
      ((m : ℝ)-j*p)*sizeMass v p j := by
  rw [← c.mean,← sub_mul]
  by_cases hj : j < v.card
  · have h : (v.card.choose (j+1) : ℝ) * ((j : ℝ)+1) =
        (v.card.choose j : ℝ) * ((v.card : ℝ)-j) := by
      rw [← Nat.cast_sub hj.le]
      exact_mod_cast Nat.choose_succ_right_eq v.card j
    unfold sizeMass
    rw [show v.card-j = v.card-(j+1)+1 by omega,pow_succ,pow_succ]
    linear_combination p^j * p * (1-p)^(v.card-(j+1)) * (1-p) * h
  · unfold sizeMass
    rw [Nat.choose_eq_zero_of_lt (show v.card < j+1 by omega)]
    rcases (le_of_not_gt hj).eq_or_lt with he|hl
    · rw [he]; simp
    · rw [Nat.choose_eq_zero_of_lt hl]; simp

theorem left_step (h : k < m) :
    sizeMass v p k ≤ sizeMass v p (k+1) ∧
    (m : ℝ)*(1-p)*(sizeMass v p (k+1)-sizeMass v p k) ≤
      ((m : ℝ)-k)*sizeMass v p (k+1) := by
  have hk : (k : ℝ)+1 ≤ m := by exact_mod_cast h
  have hp := c.pos
  have hq := c.lt
  have a : 0 < (m : ℝ)-k*p := by
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sub_pos.mpr hq).le]
  have eq := c.recurrence k
  have mono : sizeMass v p k ≤ sizeMass v p (k+1) := by
    apply le_of_mul_le_mul_left _ a
    linarith [mul_nonneg (show 0 ≤ (m : ℝ)-k-1+p by linarith) (c.nonneg (k+1))]
  refine ⟨mono, ?_⟩
  have aux := mul_le_mul_of_nonneg_right
    (show (m : ℝ)*(1-p) ≤ m-k*p by nlinarith) (sub_nonneg.mpr mono)
  linarith [mul_nonneg (sub_pos.mpr hq).le (c.nonneg (k+1))]

theorem right_step (h : m ≤ k) :
    sizeMass v p (k+1) ≤ sizeMass v p k ∧
    (m : ℝ)*(1-p)*(sizeMass v p k-sizeMass v p (k+1)) ≤
      ((k : ℝ)+1-m)*sizeMass v p k := by
  have hk : (m : ℝ) ≤ k := by exact_mod_cast h
  have hp := c.pos
  have hq := c.lt
  have a : 0 < ((k : ℝ)+1)*(1-p) := mul_pos (by positivity) (by linarith)
  have eq := c.recurrence k
  have mono : sizeMass v p (k+1) ≤ sizeMass v p k := by
    apply le_of_mul_le_mul_left _ a
    linarith [mul_nonneg (show 0 ≤ (k : ℝ)+1-m-p by linarith) (c.nonneg k)]
  refine ⟨mono, ?_⟩
  have aux := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (show (m : ℝ) ≤ k+1 by linarith) (sub_pos.mpr hq).le)
    (sub_nonneg.mpr mono)
  linarith [mul_nonneg hp.le (c.nonneg k)]

theorem window (lo : m ≤ k+R) (hi : k ≤ m+R) :
    sizeMass v p k ≤ sizeMass v p m ∧
    2*(m : ℝ)*(1-p)*(sizeMass v p m - sizeMass v p k) ≤
      (R : ℝ)*(R+1)*sizeMass v p m := by
  induction R generalizing k with
  | zero =>
    rw [show k = m by omega]
    simp
  | succ R ih =>
    by_cases h : k < m
    · obtain ⟨a,b⟩ := ih (k := k+1) (by omega) (by omega)
      obtain ⟨f,g⟩ := c.left_step h
      have bound : (m : ℝ) ≤ (k : ℝ)+(R+1) := by exact_mod_cast lo
      have u := mul_le_mul (show (m : ℝ)-k ≤ R+1 by linarith) a
        (c.nonneg (k+1)) (by positivity)
      refine ⟨f.trans a,?_⟩
      rw [Nat.cast_succ]
      linarith
    · by_cases he : k = m
      · rw [he,sub_self,mul_zero]
        exact ⟨le_rfl,mul_nonneg (by positivity) (c.nonneg m)⟩
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      obtain ⟨a,b⟩ := ih (k := j) (by omega) (by omega)
      obtain ⟨f,g⟩ := c.right_step (k := j) (by omega)
      have bound : (j : ℝ)+1 ≤ (m : ℝ)+(R+1) := by exact_mod_cast hi
      have pos : (m : ℝ) ≤ j := by exact_mod_cast (show m ≤ j by omega)
      have u := mul_le_mul (show (j : ℝ)+1-m ≤ R+1 by linarith) a
        (c.nonneg j) (by positivity)
      refine ⟨f.trans a,?_⟩
      rw [Nat.cast_succ]
      linarith

theorem mode (j : ℕ) : sizeMass v p j ≤ sizeMass v p m :=
  (c.window (R := m+j) (by omega) (by omega)).1

theorem close {e : ℝ} (lo : m ≤ k+R) (hi : k ≤ m+R)
    (err : (R : ℝ)*(R+1) ≤ e*(2*m*(1-p))) :
    (1-e)*sizeMass v p m ≤ sizeMass v p k := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast c.inside
  apply le_of_mul_le_mul_left _ (show 0 < 2*(m : ℝ)*(1-p) from
    mul_pos (by positivity) (sub_pos.mpr c.lt))
  linarith [(c.window lo hi).2,mul_le_mul_of_nonneg_right err (c.nonneg m)]

omit c in
noncomputable def flow (v : Finset α) (p : ℝ) (j : ℕ) :=
  (j : ℝ)*(1-p)*sizeMass v p j

theorem mean_le : m ≤ v.card := by
  have h : (m : ℝ) ≤ v.card := by
    rw [← c.mean]
    exact mul_le_of_le_one_right (by positivity) c.lt.le
  exact_mod_cast h

theorem abs_moment :
    (∑ j ∈ range (v.card+1), |(j : ℝ)-m| * sizeMass v p j) =
      2 * (m : ℝ)*(1-p)*sizeMass v p m := by
  let F := flow v p
  have term : ∀ j : ℕ, |(j : ℝ)-m| * sizeMass v p j =
      -(F (j+1)-F j) + 2 * (if j < m then F (j+1)-F j else 0) := by
    intro j
    have diff : F (j+1)-F j = ((m : ℝ)-j)*sizeMass v p j := by
      unfold F flow
      rw [Nat.cast_succ,c.recurrence]
      ring
    rw [diff]
    split_ifs with h
    · rw [abs_of_neg (sub_neg.mpr (by exact_mod_cast h))]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast le_of_not_gt h))]
      ring
  have filt : (range (v.card+1)).filter (fun j => j < m) = range m := by
    ext j
    simp only [mem_filter,mem_range]
    have := c.mean_le
    omega
  have top : F (v.card+1) = 0 := by
    simp [F,flow,sizeMass,Nat.choose_eq_zero_of_lt]
  have bot : F 0 = 0 := by simp [F,flow]
  simp_rw [term]
  rw [sum_add_distrib,sum_neg_distrib,← mul_sum,← sum_filter,filt,
    sum_range_sub,sum_range_sub,top,bot]
  unfold F flow
  ring

theorem mode_lower (R : ℕ) :
    (R : ℝ) ≤ (2*(R : ℝ)^2+2*m*(1-p))*sizeMass v p m := by
  let W := Ico (m-R) (m+R)
  have hcard : (W.card : ℝ) ≤ 2*R := by
    have n : W.card ≤ 2*R := by
      unfold W
      rw [Nat.card_Ico]
      omega
    exact_mod_cast n
  have term : ∀ j ∈ range (v.card+1), (R : ℝ)*sizeMass v p j ≤
      |(j : ℝ)-m| * sizeMass v p j + (if j ∈ W then (R : ℝ)*sizeMass v p m else 0) := by
    intro j _
    split_ifs with h
    · exact le_add_of_nonneg_of_le (mul_nonneg (abs_nonneg _) (c.nonneg j))
        (mul_le_mul_of_nonneg_left (c.mode j) (by positivity))
    · rw [add_zero]
      apply mul_le_mul_of_nonneg_right _ (c.nonneg j)
      by_cases low : j < m-R
      · have u : (j : ℝ)+R ≤ m := by exact_mod_cast (show j+R ≤ m by omega)
        linarith [neg_le_abs ((j : ℝ)-m)]
      · have u : (m : ℝ)+R ≤ j := by
          have h' : m+R ≤ j := le_of_not_gt (fun hj => h (mem_Ico.mpr ⟨le_of_not_gt low,hj⟩))
          exact_mod_cast h'
        linarith [le_abs_self ((j : ℝ)-m)]
  have bound := sum_le_sum term
  rw [← mul_sum,total,mul_one,sum_add_distrib,c.abs_moment,← sum_filter,
    sum_const,nsmul_eq_mul] at bound
  have sub : (range (v.card+1)).filter (fun j => j ∈ W) ⊆ W :=
    fun _ h => (mem_filter.mp h).2
  have n : (((range (v.card+1)).filter (fun j => j ∈ W)).card : ℝ) ≤ W.card :=
    by exact_mod_cast card_le_card sub
  linarith [mul_le_mul_of_nonneg_right (n.trans hcard)
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) R) (c.nonneg m))]

theorem sqrt_lower : 1 / (8 * Real.sqrt m) ≤ sizeMass v p m := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast c.inside
  have root : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have n : 1 ≤ (m.sqrt : ℝ) := by exact_mod_cast Nat.sqrt_pos.mpr c.inside
  have a : (m.sqrt : ℝ)^2 ≤ m := by
    rw [sq]
    exact_mod_cast Nat.sqrt_le m
  have b : (m : ℝ) < ((m.sqrt : ℝ)+1)^2 := by exact_mod_cast Nat.lt_succ_sqrt' m
  have h : Real.sqrt m ≤ (m.sqrt : ℝ)+1 := Real.sqrt_le_iff.mpr ⟨by positivity,b.le⟩
  have h1 : 2*(m.sqrt : ℝ)^2+2*m*(1-p) ≤ 4*m := by
    linarith [mul_pos hm c.pos]
  have bound := (c.mode_lower m.sqrt).trans (mul_le_mul_of_nonneg_right h1 (c.nonneg m))
  apply (div_le_iff₀ (by positivity : 0 < 8*Real.sqrt m)).mpr
  apply le_of_mul_le_mul_left _ root
  have eq : Real.sqrt m * (sizeMass v p m * (8*Real.sqrt m)) =
      8*m*sizeMass v p m := by
    calc
      _ = 8*(Real.sqrt m)^2*sizeMass v p m := by ring
      _ = _ := by rw [Real.sq_sqrt hm.le]
  rw [eq]
  linarith

theorem sqrt_upper (hp : p ≤ 1/2) : sizeMass v p m ≤ 4 / Real.sqrt m := by
  let n := m.sqrt / 2
  have hn : n ≤ m := by
    have h := Nat.sqrt_le m
    unfold n
    nlinarith [Nat.div_mul_le_self m.sqrt 2]
  have small : (n : ℝ)*(n+1) ≤ (1/2 : ℝ)*(2*m*(1-p)) := by
    have h : 2*n*(n+1) ≤ m := by
      have h2 : 2*n ≤ m.sqrt := by unfold n; omega
      by_cases h0 : n = 0
      · simp [h0]
      exact le_trans (Nat.mul_le_mul h2 (by omega : n+1 ≤ m.sqrt)) (Nat.sqrt_le m)
    have h' : 2*(n : ℝ)*(n+1) ≤ m := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) m)]
  have sub : Icc (m-n) m ⊆ range (v.card+1) := by
    intro j hj
    exact mem_range.mpr (Nat.lt_succ_of_le ((mem_Icc.mp hj).2.trans c.mean_le))
  have h : (∑ _j ∈ Icc (m-n) m, (1-(1/2 : ℝ))*sizeMass v p m) ≤ 1 := by
    refine le_trans ?_ (total (v := v) (p := p)).le
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => c.nonneg j))
    apply sum_le_sum
    intro j hj
    obtain ⟨a,b⟩ := mem_Icc.mp hj
    exact c.close (k := j) (R := n) (by omega) (by omega) small
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,show m+1-(m-n) = n+1 by omega,
    Nat.cast_add,Nat.cast_one] at h
  have hm : 0 < (m : ℝ) := by exact_mod_cast c.inside
  have sq : Real.sqrt m ≤ (m.sqrt : ℝ)+1 := Real.sqrt_le_iff.mpr
    ⟨by positivity,by exact_mod_cast (Nat.lt_succ_sqrt' m).le⟩
  have hu : (m.sqrt : ℝ)+1 ≤ 2*(n+1) := by
    exact_mod_cast (show m.sqrt+1 ≤ 2*(n+1) by unfold n; omega)
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hm)).mpr
  linarith [mul_le_mul_of_nonneg_left (sq.trans hu) (c.nonneg m)]

theorem mass_bounds (hp : p ≤ 1/2) (lo : m ≤ k+R) (hi : k ≤ m+R)
    (small : 2*(R : ℝ)*(R+1) ≤ m) :
    1 / (16 * Real.sqrt m) ≤ sizeMass v p k ∧ sizeMass v p k ≤ 4 / Real.sqrt m := by
  have err : (R : ℝ)*(R+1) ≤ (1/2 : ℝ)*(2*m*(1-p)) := by
    linarith [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) m)]
  refine ⟨?_,(c.mode k).trans (c.sqrt_upper hp)⟩
  have heq : 1 / (16 * Real.sqrt m) = (1-(1/2 : ℝ)) * (1 / (8 * Real.sqrt m)) := by
    rw [div_mul_eq_div_div, div_mul_eq_div_div]
    ring
  rw [heq]
  exact (mul_le_mul_of_nonneg_left c.sqrt_lower (by norm_num)).trans (c.close lo hi err)

theorem ratio {j : ℕ} {e : ℝ}
    (lo : m ≤ k+R) (hi : k ≤ m+R) (lo' : m ≤ j+R) (hi' : j ≤ m+R)
    (he : 0 ≤ e) (hs : e ≤ 1/2) (err : (R : ℝ)*(R+1) ≤ e*(2*m*(1-p))) :
    |sizeMass v p k / sizeMass v p j - 1| ≤ 2*e := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast c.inside
  have pos : 0 < sizeMass v p m := lt_of_lt_of_le (by positivity) c.sqrt_lower
  have hj := c.close lo' hi' err
  have hk := c.close lo hi err
  have hp := lt_of_lt_of_le (mul_pos (by linarith : 0 < 1-e) pos) hj
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor
  · linarith [mul_le_mul_of_nonneg_left (c.mode j) (show 0 ≤ 1-2*e by linarith),
      mul_nonneg he pos.le]
  · linarith [c.mode k, mul_le_mul_of_nonneg_left hj he,
      mul_nonneg (mul_nonneg he (show 0 ≤ 1-2*e by linarith)) pos.le]

theorem ratio_explicit {j : ℕ} (hp : p ≤ 1/2)
    (lo : m ≤ k+R) (hi : k ≤ m+R) (lo' : m ≤ j+R) (hi' : j ≤ m+R)
    (small : 2*(R : ℝ)*(R+1) ≤ m) :
    |sizeMass v p k / sizeMass v p j - 1| ≤ 2*((R : ℝ)*(R+1)/m) := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast c.inside
  apply c.ratio lo hi lo' hi' (by positivity) ((div_le_iff₀ hm).mpr (by linarith))
  have h : (m : ℝ) ≤ 2*m*(1-p) := by linarith [mul_le_mul_of_nonneg_left hp hm.le]
  have h' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (R : ℝ)*(R+1)/m)
  rwa [div_mul_cancel₀ _ hm.ne'] at h'

theorem mid_window [DecidableEq α] (H : Finset (Finset α))
    {s i : ℕ} {w μ A b : ℝ} {d : Finset α} (hne : v.Nonempty)
    (hd : d ∈ voidSets H v s) (hi : s+i ≤ v.card)
    (hp : p ≤ 1/2) (hw : w = p/(1-p))
    (hm : 0 < μ) (ha : 0 ≤ A) (hk : (i : ℝ) ≤ A*μ)
    (hb : activity H v w d ≤ 2*μ)
    (he : deviation (activity H v w) (peak H v hne w) μ d ≤ b)
    (lo : m ≤ s+R) (up : s+i ≤ m+R) (small : 2*(R : ℝ)*(R+1) ≤ m) :
    freeMass H v s i d + target v s (Real.exp (-μ)) (poissonMass μ i) d ≤
      (32 * Real.sqrt m * Real.exp ((A+4)*b) * poissonMass μ i) *
        ∑ a ∈ fibre H v d, bernWeight v p a := by
  have hpos : 0 < (m : ℝ) := by exact_mod_cast c.inside
  have h := mid_density H hne hd hi c.pos.le c.lt hw hm ha hk hb he
    (by positivity : 0 < 1 / (16 * Real.sqrt m))
    (c.mass_bounds (k := s) hp lo (by omega) small).1
    (c.mass_bounds (k := s+i) hp (by omega) up small).1
  rw [one_div, div_inv_eq_mul] at h
  convert h using 1
  ring

theorem far_window [DecidableEq α] (H : Finset (Finset α))
    {s i : ℕ} {μ : ℝ} {d : Finset α} (hd : d.card = s) (hi : s+i ≤ v.card)
    (hp : p ≤ 1/2) (hm : 0 ≤ μ)
    (lo : m ≤ s+R) (up : s+i ≤ m+R) (small : 2*(R : ℝ)*(R+1) ≤ m) :
    freeMass H v s i d + target v s (Real.exp (-μ)) (poissonMass μ i) d ≤
      (((v.card.choose i : ℝ)*(p/(1-p))^i + μ^i/(i.factorial : ℝ)) *
        (16 * Real.sqrt m)) * bernWeight v p d := by
  have hpos : 0 < (m : ℝ) := by exact_mod_cast c.inside
  have h := far_density H hd hi c.pos.le c.lt hm
    (by positivity : 0 < 1 / (16 * Real.sqrt m))
    (c.mass_bounds (k := s) hp lo (by omega) small).1
    (c.mass_bounds (k := s+i) hp (by omega) up small).1
  rwa [one_div, div_inv_eq_mul] at h

open Filter Topology in
omit c in
theorem uniform_ratio {ι : Type*} {l : Filter ι} {V : ι → Finset α} {P : ι → ℝ}
    {M W : ι → ℕ} (cent : ∀ᶠ n in l, Center (V n) (P n) (M n) ∧ P n ≤ 1/2)
    (thin : Tendsto (fun n => (W n : ℝ)^2 / M n) l (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in l, ∀ k j : ℕ,
      M n ≤ k+W n → k ≤ M n+W n → M n ≤ j+W n → j ≤ M n+W n →
      |sizeMass (V n) (P n) k / sizeMass (V n) (P n) j - 1| < ε := by
  intro ε hε
  have t : 0 < min (1/4 : ℝ) (ε/4) := by positivity
  filter_upwards [cent, thin.eventually (gt_mem_nhds t)] with n hc h
  obtain ⟨hc,hp⟩ := hc
  change (W n : ℝ)^2 / M n < min (1/4 : ℝ) (ε/4) at h
  have hm : 0 < (M n : ℝ) := by exact_mod_cast hc.inside
  have hW : (W n : ℝ) ≤ (W n : ℝ)^2 := by
    exact_mod_cast (show W n ≤ (W n)^2 by nlinarith)
  have h1 := (div_lt_iff₀ hm).mp (lt_min_iff.mp h).1
  have h2 := (div_lt_iff₀ hm).mp (lt_min_iff.mp h).2
  intro k j a b d f
  refine lt_of_le_of_lt (hc.ratio_explicit hp a b d f (by linarith)) ?_
  rw [← mul_div_assoc,div_lt_iff₀ hm]
  linarith

end Center
end Conditioning
