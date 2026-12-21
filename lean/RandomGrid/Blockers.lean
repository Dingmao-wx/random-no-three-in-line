import RandomGrid.Formula9

/-! Every positive prefix is a restriction of a legal marked solution.
An ordered candidate pair at distinct sites has at most one past blocker. -/
namespace RandomGrid.Tagged
open Finset Real Coupling
noncomputable section

variable {n k r : ℕ} {q : ℝ}
abbrev Letter (n : ℕ) := Point n × Bool
def star (x y z : Letter n) :=
  x.1 ≠ y.1 ∧ x.1 ≠ z.1 ∧ y.1 ≠ z.1 ∧ det x.1 y.1 z.1 = 0

theorem common_line {x w y z : Point n} (hyz : y ≠ z) (hx : det x y z = 0)
    (hw : det w y z = 0) : det x w y = 0 := by
  have aux (a : Point n → ℤ) (ha : a y ≠ a z)
      (he : (a z-a y)*det x w y = (a y-a w)*det x y z - (a y-a x)*det w y z) :
      det x w y = 0 := by
    exact (mul_eq_zero.mp (he.trans (by simp [hx,hw]))).resolve_left (sub_ne_zero.mpr (Ne.symm ha))
  by_cases h : (y.1.val:ℤ) = z.1.val
  · have h' : (y.2.val:ℤ) ≠ z.2.val := by
      intro ht
      apply hyz
      exact Prod.ext (Fin.ext (by exact_mod_cast h)) (Fin.ext (by exact_mod_cast ht))
    apply aux (fun a => (a.2.val:ℤ)) h'
    unfold det
    ring
  · apply aux (fun a => (a.1.val:ℤ)) h
    unfold det
    ring

def gridLaw (hq : 1 < q) (hs : 0 < overlapSum (grid n) (layer (grid n) k) r q) :=
  (markedData grid_sub grid_card hq hs).ordered.toPrefix

def Valid (a : List (Letter n)) :=
  a.Nodup ∧ ∃ C X : Finset (Point n), Legal X ∧ ∀ x ∈ a, x ∈ marked C X

theorem valid_prefix (hq : 1 < q) (hs : 0 < overlapSum (grid n) (layer (grid n) k) r q)
    {a : List (Letter n)} (ha : 0 < (gridLaw hq hs).mass a) : Valid a := by
  let A := markedData grid_sub grid_card hq hs
  change 0 < ∑ b ∈ words (alphabet (grid n)) (k-a.length), A.atom (b++a) at ha
  have he : ∃ b : List (Letter n), ∃ j ∈ pairs (grid n) (layer (grid n) k) r,
      b++a ∈ orders (A.sets j) := by
    by_contra h
    apply ha.ne'
    apply sum_eq_zero
    intro b _
    exact sum_eq_zero fun j hj => if_neg (fun hb => h ⟨b,j,hj,hb⟩)
  obtain ⟨b,j,hj,hord⟩ := he
  have hn := (mem_orders.mp hord).nodup_iff.mpr (nodup_toList _)
  have hx := (mem_layer.mp (mem_filter.mp (mem_sigma.mp hj).2).1).2
  refine ⟨hn.of_append_right,j.1,j.2,hx,?_⟩
  intro x hxa
  change x ∈ A.sets j
  rw [← orders_set hord]
  exact List.mem_toFinset.mpr (List.mem_append_right b hxa)

theorem site_mem {C X : Finset (Point n)} {x : Letter n} (hx : x ∈ marked C X) :
    x.1 ∈ X ∧ x = label C x.1 := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact ⟨hy,rfl⟩

theorem Valid.no_star {a : List (Letter n)} (h : Valid a)
    {x y z : Letter n} (hx : x ∈ a) (hy : y ∈ a) (hz : z ∈ a) :
    ¬ star x y z := by
  obtain ⟨_,_,_,hl,hm⟩ := h
  rintro ⟨h₁,h₂,h₃,he⟩
  exact hl _ (site_mem (hm x hx)).1 _ (site_mem (hm y hy)).1 _ (site_mem (hm z hz)).1 h₁ h₃ h₂ he

def blockers (a : List (Letter n)) (y z : Letter n) := by
  classical
  exact a.toFinset.filter (fun x => star x y z)

theorem single_blocker {a : List (Letter n)} {y : Letter n} (h : Valid (y::a))
    (z : Letter n) : (blockers a y z).card ≤ 1 := by
  classical
  obtain ⟨_,C,X,hl,hm⟩ := h
  rw [card_le_one]
  intro x hx w hw
  obtain ⟨ha,hxy,_,hyz,he⟩ := mem_filter.mp hx
  obtain ⟨hb,hwy,_,_,he'⟩ := mem_filter.mp hw
  obtain ⟨hx',hx''⟩ := site_mem (hm x (List.mem_cons_of_mem _ (List.mem_toFinset.mp ha)))
  obtain ⟨hw',hw''⟩ := site_mem (hm w (List.mem_cons_of_mem _ (List.mem_toFinset.mp hb)))
  have hy := (site_mem (hm y (List.mem_cons_self ..))).1
  by_cases heq : x.1 = w.1
  · exact hx''.trans ((congrArg (label C) heq).trans hw''.symm)
  · exact False.elim (hl _ hx' _ hw' _ hy heq hwy hxy (common_line hyz he he'))

end
end RandomGrid.Tagged
