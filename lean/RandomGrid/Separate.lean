import RandomGrid.Eligible

/-! Ordered high pairs extend a set of mutually separated endpoints. -/
namespace RandomGrid.Scan.Params
open Finset Real
noncomputable section
open scoped Classical
variable {n : ℕ} {c : Params n} {x u v : Point n}
  {F A B : Finset (Point n)} {e : Edge n}

def apart (c : Params n) (u v : Point n) := u ≠ v ∧ c.E < ht (joinDir u v)
def separated (c : Params n) (F : Finset (Point n)) :=
  ∀ u ∈ F, ∀ v ∈ F, u ≠ v → c.E < ht (joinDir u v)

theorem apart.symm (h : c.apart u v) : c.apart v u :=
  ⟨h.1.symm,by rw [join_symm]; exact h.2⟩

theorem separated.insert (hs : c.separated F) (hu : ∀ v ∈ F, c.apart v u) :
    c.separated (insert u F) := by
  intro a ha b hb hab
  rcases mem_insert.mp ha with rfl|ha₁ <;> rcases mem_insert.mp hb with rfl|hb₁
  · contradiction
  · exact (hu b hb₁).symm.2
  · exact (hu a ha₁).2
  · exact hs a ha₁ b hb₁ hab

theorem apart_of_clear (hp : prior x e.1 e.2) (he : ¬c.conflict x u e) :
    c.apart u e.1 ∧ c.apart u e.2 := by
  have hn : e.1 ∉ through (joinDir x u) x := fun h => he (Or.inl (mem_union_left _ h))
  have h₁ : u ≠ e.1 := by
    intro hu
    apply hn
    rw [mem_through,← hu]
    exact (joined _ _).symm
  have h₂ : u ≠ e.2 := by
    intro hu
    apply hn
    rw [mem_through,hu,← hp.directions.1]
    exact (joined _ _).symm
  exact ⟨⟨h₁,lt_of_not_ge (fun h =>
    he (Or.inl (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩))))⟩,
    ⟨h₂,lt_of_not_ge (fun h => he (Or.inr h))⟩⟩

theorem Tuning.cut_gt (h : c.Tuning) : c.E ≤ cutoff n := by
  rw [h.cut,cutoff]
  exact Nat.ceil_mono (pow_le_pow_right₀ (by linarith [h.large]) (by decide))

theorem Tuning.fresh_pair (h : c.Tuning) (he : e ∈ c.eligible x F) :
    c.apart e.1 e.2 ∧ ∀ u ∈ insert x F, c.apart u e.1 ∧ c.apart u e.2 := by
  obtain ⟨hh,hf⟩ := mem_filter.mp he
  obtain ⟨hp,hd⟩ := mem_filter.mp hh
  have ha := in_pairs hp
  have ht := h.cut_gt.trans_lt hd
  refine ⟨⟨ha.ne.1,by rw [ha.directions.2]; exact ht⟩,?_⟩
  intro u hu
  rcases mem_insert.mp hu with rfl|hu
  · exact ⟨⟨ha.ne.2.1,ht⟩,⟨ha.ne.2.2,by rw [← ha.directions.1]; exact ht⟩⟩
  · exact apart_of_clear ha (hf u hu)

structure Good (c : Params n) (x : Point n) (A B : Finset (Point n)) : Prop where
  disjoint : Disjoint A B
  absent : x ∉ A ∪ B
  spread : c.separated (insert x (A ∪ B))

theorem good_empty (c : Params n) (x : Point n) : c.Good x ∅ ∅ :=
  ⟨by simp,by simp,by simp [separated]⟩

theorem Good.extend (g : c.Good x A B) (h : c.Tuning)
    (he : e ∈ c.eligible x (A ∪ B)) :
    e.1 ∉ A ∪ B ∧ e.2 ∉ A ∪ B ∧ c.Good x (insert e.1 A) (insert e.2 B) := by
  obtain ⟨ha,hf⟩ := h.fresh_pair he
  have hj : e.1 ∉ A ∪ B := fun hm => (hf _ (mem_insert_of_mem hm)).1.1 rfl
  have hi : e.2 ∉ A ∪ B := fun hm => (hf _ (mem_insert_of_mem hm)).2.1 rfl
  have hx := hf x (mem_insert_self _ _)
  refine ⟨hj,hi,?_,?_,?_⟩
  · simp only [mem_union,not_or] at hj hi
    simp [disjoint_insert_left,disjoint_insert_right,ha.1,ha.1.symm,hj.2,hi.1,g.disjoint]
  · have hh := g.absent
    simp only [mem_union,not_or] at hh
    simp [hx.1.1,hx.2.1,hh.1,hh.2]
  · have hh : insert x (insert e.1 A ∪ insert e.2 B) =
        insert e.1 (insert e.2 (insert x (A ∪ B))) := by
      ext
      simp only [mem_insert,mem_union]
      tauto
    rw [hh]
    refine (g.spread.insert (fun v hv => (hf v hv).2)).insert ?_
    intro v hv
    rcases mem_insert.mp hv with rfl|hv
    · exact ha.symm
    · exact (hf _ hv).1

end
end RandomGrid.Scan.Params
