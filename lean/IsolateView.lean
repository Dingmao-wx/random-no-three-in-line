import VacancyFlow

/-! A readout of the rank and the isolates. Each isolated site affects at most one count. -/
namespace Conditioning.Bridges
open Finset Real Decouple Stein Slices
noncomputable section
variable {α : Type*} [DecidableEq α] [Fintype α] {p : ℝ}
variable {m K : ℕ} (H : Finset (Finset α))
variable (r : Finset α → ℕ)
variable {ι X : Type*} {A : Action ι X} {z : ι} {I : List ι}
variable (view : ℕ → Finset α → X)

def Display (A : Action ι X) (z : ι) (I : List ι) : Prop :=
  (∀ k s, view (k+1) s = A.go z 1 (view k s)) ∧
    ∀ k s x, x ∉ s → view k (insert x s) = view k s ∨
      ∃ i ∈ I, view k (insert x s) = A.go i 1 (view k s)

def observe (s : Finset α) := view (r s) (iso H s)
variable {f : X → ℝ} {V W : ℝ}

omit [Fintype α] in
theorem display_step (hd : Display view A z I) (hw : 0 ≤ W)
    (hi : ∀ j ∈ I, Slope A j f W) (k : ℕ) (s : Finset α) (x : α) :
    |f (view k (insert x s)) - f (view k s)| ≤ W := by
  by_cases hx : x ∈ s
  · rwa [insert_eq_of_mem hx,sub_self,abs_zero]
  rcases hd.2 k s x hx with hh|⟨i,hi',he⟩
  · rwa [hh,sub_self,abs_zero]
  rw [he]
  exact hi i hi' _

omit [Fintype α] in
theorem display_subset (hd : Display view A z I) (hw : 0 ≤ W)
    (hi : ∀ j ∈ I, Slope A j f W) (k : ℕ) {s t : Finset α} (hs : t ⊆ s) :
    |f (view k t) - f (view k s)| ≤ W * (s \ t).card := by
  have hh (u : Finset α) : |f (view k t) - f (view k (u ∪ t))| ≤ W * u.card := by
    induction u using Finset.induction_on with
    | empty => simp
    | @insert a u ha ih =>
      rw [insert_union,card_insert_of_not_mem ha,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
      refine (abs_sub_le _ (f (view k (u ∪ t))) _).trans (add_le_add ih ?_)
      rw [abs_sub_comm]
      exact display_step view hd hw hi k _ _
  simpa only [sdiff_union_of_subset hs] using hh (s \ t)

omit [Fintype α] in
theorem decreased {s : Finset α} {x : α} (hx : x ∉ iso H (insert x s)) :
    iso H (insert x s) ⊆ iso H s := by
  intro y hy
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hy
  exact mem_sdiff.mpr ⟨(mem_insert.mp ha).resolve_left (fun he => hx (he ▸ hy)),
    fun hh => hb (core_mono H (subset_insert ..) hh)⟩

theorem isolate_cost (hd : Display view A z I) (hw : 0 ≤ W)
    (hi : ∀ j ∈ I, Slope A j f W) (k : ℕ) (s : Finset α) (x : α) :
    |f (view k (iso H (insert x s))) - f (view k (iso H s))| ≤
      W * ((freeWeight H univ).val x (insert x s) + (removed H s x).card) := by
  by_cases hx : x ∈ iso H (insert x s)
  · have he : (freeWeight H univ).val x (insert x s) = 1 := by simp [freeWeight,hx]
    rw [he,insert_iso H hx]
    exact (display_step view hd hw hi k _ _).trans
      (le_mul_of_one_le_right hw (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  have he : (freeWeight H univ).val x (insert x s) = 0 := by simp [freeWeight,hx]
  rw [he,zero_add]
  exact display_subset view hd hw hi k (decreased H hx)

omit [Fintype α] in
theorem rank_cost (hd : Display view A z I) (hz : Slope A z f V)
    (s : Finset α) {i j : ℕ} (h : i = j ∨ i = j + 1 ∨ j = i + 1) :
    |f (view i s) - f (view j s)| ≤ V * |(i:ℝ)-j| := by
  rcases h with rfl|rfl|rfl
  · simp
  · rw [hd.1,Nat.cast_add,Nat.cast_one,add_sub_cancel_left,abs_one,mul_one]
    exact hz _
  rw [abs_sub_comm,abs_sub_comm (↑i:ℝ),hd.1,Nat.cast_add,Nat.cast_one,
    add_sub_cancel_left,abs_one,mul_one]
  exact hz _

end
end Conditioning.Bridges
