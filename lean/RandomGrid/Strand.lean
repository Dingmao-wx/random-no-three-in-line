import RandomGrid.LevelSum

/-! Centres whose indices run through a fixed residue class. The last
cell can be short and the modulus need not divide the grid size. -/
namespace RandomGrid.Directions
open Real Finset
noncomputable section
variable {n h r i : ℕ}

def strand (n h r : ℕ) := (n-1-r)/h + 1

def strandNode (n h r i : ℕ) := (2*((r:ℝ)+i*h)+1)/n-1

theorem strand_bounds (hr : r < h) (hh : h ≤ n) :
    n ≤ r + strand n h r*h ∧ r + strand n h r*h < n+h := by
  have hp := Nat.zero_lt_of_lt hr
  have hd := Nat.mod_add_div (n-1-r) h
  have hm := Nat.mod_lt (n-1-r) hp
  rw [strand,Nat.add_mul,one_mul,Nat.mul_comm _ h]
  omega

theorem strand_iff (hr : r < h) (hh : h ≤ n) :
    i < strand n h r ↔ r+i*h < n := by
  obtain ⟨ha,hb⟩ := strand_bounds hr hh
  constructor
  · intro hi
    have hx := Nat.mul_le_mul_right h hi
    rw [Nat.succ_mul] at hx
    omega
  · contrapose!
    intro hi
    exact ha.trans (Nat.add_le_add_left (Nat.mul_le_mul_right h hi) r)

theorem strand_range (hr : r < h) (hh : h ≤ n) (hi : i < strand n h r) :
    strandNode n h r i ∈ Set.Icc (-1:ℝ) 1 := by
  let u : Fin n := ⟨r+i*h,(strand_iff hr hh).mp hi⟩
  have hu : strandNode n h r i = centre u := by
    simp [strandNode,centre,u]
  rw [hu]
  exact Set.Ioo_subset_Icc_self (centre_range u)

theorem strand_near (hr : r < h) (hh : h ≤ n) (hi : i < strand n h r) :
    |strandNode n h r i - leftEnd (strand n h r) i| ≤ 4/(strand n h r:ℝ) := by
  let N := strand n h r
  have hn : (0:ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hr).trans_le hh
  have hp : (0:ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt hi
  have hh' : (h:ℝ) ≤ n := by exact_mod_cast hh
  have hi' : (i:ℝ) ≤ N := by exact_mod_cast hi.le
  have hu : (r:ℝ)+N*h ≤ n+h-1 := by
    have h' : (r:ℝ)+N*h+1 ≤ n+h := by exact_mod_cast (strand_bounds hr hh).2
    linarith
  have hl : (n:ℝ) ≤ r+N*h := by exact_mod_cast (strand_bounds hr hh).1
  have h₁ := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) i)
  have h₂ := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) i)
  have h₃ : 0 ≤ ((N:ℝ)-i)*r := mul_nonneg (by linarith) (by positivity)
  have h₄ : 0 ≤ ((N:ℝ)-i)*(h-r-1) := by
    have ha : (r:ℝ)+1 ≤ h := by exact_mod_cast hr
    exact mul_nonneg (by linarith) (by linarith)
  have h₅ := mul_le_mul_of_nonneg_left hh' hp.le
  change |strandNode n h r i - leftEnd N i| ≤ 4/(N:ℝ)
  have he : strandNode n h r i - leftEnd N i =
      ((2*((r:ℝ)+i*h)+1)*N-2*i*n)/(n*N) := by
    unfold strandNode leftEnd
    field_simp
    ring
  rw [he,abs_div,abs_of_pos (mul_pos hn hp),
    show 4/(N:ℝ) = (4*n)/(n*(N:ℝ)) by field_simp; ring,
    div_le_div_iff_of_pos_right (mul_pos hn hp),abs_le]
  constructor <;> linarith [mul_pos hp hn]

theorem strand_length (hr : r < h) (hh : h ≤ n) :
    |(strand n h r:ℝ) - n/(h:ℝ)| ≤ 1 := by
  have ha : (n:ℝ) ≤ r+(strand n h r:ℝ)*h := by exact_mod_cast (strand_bounds hr hh).1
  have hb : (r:ℝ)+(strand n h r:ℝ)*h < n+h := by exact_mod_cast (strand_bounds hr hh).2
  have hc : (r:ℝ) < h := by exact_mod_cast hr
  have hp : (0:ℝ) < h := by exact_mod_cast Nat.zero_lt_of_lt hr
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_right _ hp <;> field_simp <;> linarith [Nat.cast_nonneg (α := ℝ) r]

end
end RandomGrid.Directions
