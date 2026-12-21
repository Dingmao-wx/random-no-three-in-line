import RandomGrid.ScanProcess

/-! Two pencils of lines. Off the joining line, each ordered pair
of directions is used by at most one site. -/
namespace RandomGrid.Scan
open Finset Real
noncomputable section
open scoped Classical
variable {n : ℕ} {x y i j : Point n}

theorem off_left (h : off x y i) : x ≠ i := by
  rintro rfl
  exact h (by simp [det])

theorem off_right (h : off x y i) : y ≠ i := by
  rintro rfl
  exact h (by unfold det; ring)

theorem off_separate (h : off x y i) : joinDir x i ≠ joinDir y i := by
  intro he
  have hy := joined y i
  rw [← he] at hy
  exact h (key_collinear ((joined x i).trans hy.symm) (joined x i))

theorem intersection_unique (h : off x y i)
    (hx : key (joinDir x i) i = key (joinDir x i) j)
    (hy : key (joinDir y i) i = key (joinDir y i) j) : i = j :=
  Classical.byContradiction fun he => off_separate h (key_unique he hx hy)

def outside (x y : Point n) := univ.filter (off x y)

theorem join_injective (x y : Point n) :
    Set.InjOn (fun i => (joinDir x i,joinDir y i)) ↑(outside x y) := by
  intro i hi j _ he
  obtain ⟨ha,hb⟩ := Prod.mk.inj he
  apply intersection_unique (mem_filter.mp hi).2
  · exact (joined x i).symm.trans (by rw [ha,joined])
  · exact (joined y i).symm.trans (by rw [hb,joined])

theorem two_pencils (x y : Point n) (f g : Dir n → ℝ)
    (hf : ∀ d, 0 ≤ f d) (hg : ∀ d, 0 ≤ g d) :
    (∑ i ∈ outside x y, f (joinDir x i)*g (joinDir y i)) ≤ (∑ d, f d)*(∑ d, g d) := by
  let M := (outside x y).image (fun i => (joinDir x i,joinDir y i))
  have hb : (∑ p ∈ M, f p.1*g p.2) ≤ ∑ p ∈ univ ×ˢ univ, f p.1*g p.2 :=
    sum_le_sum_of_subset_of_nonneg (fun _ _ => mem_product.mpr ⟨mem_univ _,mem_univ _⟩)
      (fun p _ _ => mul_nonneg (hf p.1) (hg p.2))
  unfold M at hb
  rw [sum_image (join_injective x y),sum_product] at hb
  simpa only [← mul_sum,← sum_mul] using hb

theorem pencil (x : Point n) (S : Finset (Point n)) {f : Dir n → ℝ} (hf : ∀ d, 0 ≤ f d) :
    ∑ i ∈ S, f (joinDir x i) ≤ 2*n * ∑ d : Dir n, f d / ht d := by
  rw [← sum_fiberwise S (joinDir x),mul_sum]
  apply sum_le_sum
  intro d _
  have hs : S.filter (fun i => joinDir x i = d) ⊆ through d x := by
    intro i hi
    rw [mem_through,← (mem_filter.mp hi).2]
    exact (joined x i).symm
  refine le_trans (sum_le_card_nsmul _ _ (f d) ?_) ?_
  · intro i hi
    rw [(mem_filter.mp hi).2]
  · rw [nsmul_eq_mul]
    have hc := (Nat.cast_le (α := ℝ) |>.mpr (card_le_card hs)).trans (through_card d x)
    refine (mul_le_mul_of_nonneg_right hc (hf d)).trans_eq ?_
    ring

end
end RandomGrid.Scan
