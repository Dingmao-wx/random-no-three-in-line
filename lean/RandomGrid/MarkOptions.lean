import RandomGrid.Extension
import RandomGrid.WitnessQ

/-! A temporary direction costs one. On any other direction a new
successful witness must be supplied. -/
namespace RandomGrid.Scan.Params
open Real Finset
noncomputable section
open scoped Classical
variable {n : ℕ} (c : Params n)

def temporary (F : Finset (Point n)) (x : Point n) :=
  shortDirs n c.E ∪ F.image (joinDir x)

def candidates (F : Finset (Point n)) (x y i : Point n) :=
  through (joinDir x i) i \ insert i (insert x (insert y F))

def options (F : Finset (Point n)) (x y i : Point n) : Finset (Finset (Point n)) :=
  if joinDir x i ∈ c.temporary F x then {∅}
  else (candidates F x y i).image (fun j => {j})

theorem temporary_card (F : Finset (Point n)) (x : Point n) :
    (c.temporary F x).card ≤ 9*c.E^2+F.card :=
  (card_union_le _ _).trans (Nat.add_le_add (short_card n c.E) card_image_le)

variable {c} {F T : Finset (Point n)} {x y i j : Point n}

theorem option_mem (h : T ∈ c.options F x y i) :
    T = ∅ ∨ ∃ j ∈ candidates F x y i, T = {j} := by
  unfold options at h
  split at h
  · exact Or.inl (mem_singleton.mp h)
  · obtain ⟨j,hj,he⟩ := mem_image.mp h
    exact Or.inr ⟨j,hj,he.symm⟩

theorem option_small (h : T ∈ c.options F x y i) : T.card ≤ 1 := by
  rcases option_mem h with rfl|⟨j,_,rfl⟩ <;> simp

theorem option_site (h : T ∈ c.options F x y i) (hj : j ∈ T) :
    key (joinDir x i) j = key (joinDir x i) i ∧ j ≠ i ∧ j ≠ x ∧ j ≠ y ∧ j ∉ F := by
  have hz : j ∈ candidates F x y i := by
    rcases option_mem h with he|⟨z,hz,he⟩
    · rw [he] at hj
      exact False.elim (not_mem_empty _ hj)
    · rw [he,mem_singleton] at hj
      rwa [hj]
  unfold candidates at hz
  rw [mem_sdiff,mem_through] at hz
  simp only [mem_insert,not_or] at hz
  exact hz

theorem options_load (c : Params n) (F : Finset (Point n)) (x y i : Point n)
    (hu : ∀ j, c.u j ≤ (1/2)/(n:ℝ)) :
    (∑ T ∈ c.options F x y i, ∏ j ∈ T, c.u j) ≤ side (c.temporary F x) (joinDir x i) := by
  unfold options side
  split
  next h =>
    simp only [sum_singleton,prod_empty,if_pos h]
    exact le_add_of_nonneg_right (by positivity)
  next h =>
    rw [zero_add]
    have he := load_bound (by norm_num : (0:ℝ) ≤ 1/2) hu (joinDir x i) i
    rw [show (2:ℝ)*(1/2) = 1 by norm_num] at he
    rw [sum_image]
    · simp only [prod_singleton]
      exact (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun j _ _ => c.nonneg j)).trans
        he
    · intro j _ k _ he
      simpa using he

theorem witness_option {s : State n} (ho : off x y i) (hw : c.witnessed s x i) :
    ∃ T ∈ c.options F x y i, T ⊆ s.wins := by
  unfold options
  split
  · exact ⟨∅,mem_singleton_self _,empty_subset _⟩
  next h =>
    rcases hw with hl|⟨j,hj,hx,hi,he⟩
    · exact False.elim (h (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hl⟩)))
    have hy : j ≠ y := by
      rintro rfl
      exact off_separate ho (join_eq (off_right ho) he).symm
    have hf : j ∉ F := by
      intro hj'
      have hd := join_eq hx.symm ((joined x i).trans he.symm)
      exact h (mem_union_right _ (mem_image.mpr ⟨j,hj',hd⟩))
    have hc : j ∈ candidates F x y i := by simp [candidates,he,hi,hx,hy,hf]
    exact ⟨{j},mem_image_of_mem _ hc,singleton_subset_iff.mpr hj⟩

end
end RandomGrid.Scan.Params
