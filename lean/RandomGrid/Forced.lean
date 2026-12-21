import RandomGrid.Blockers

/-! A past blocker forces zero conditional probability; its contribution
is the full previous mass, not just a quadratic estimate. -/
namespace RandomGrid.Tagged
open Finset Real Coupling
noncomputable section
variable {n k r : ℕ} {q : ℝ}

def indicator (y z x : Letter n) : ℝ := by
  classical
  exact if star x y z then 1 else 0

theorem blocker_count (a : List (Letter n)) (hn : a.Nodup) (y z : Letter n) :
    (a.map (indicator y z)).sum = ((blockers a y z).card : ℝ) := by
  classical
  rw [← List.sum_toFinset _ hn]
  unfold indicator blockers
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem forced_zero (hq : 1 < q) (hs : 0 < overlapSum (grid n) (layer (grid n) k) r q)
    {a : List (Letter n)} {y z : Letter n} (hb : (blockers a y z).Nonempty) :
    (gridLaw hq hs).nextProb (y::a) z = 0 := by
  let L := gridLaw hq hs
  have hz : L.mass (z::y::a) = 0 := by
    rcases (L.nn (z::y::a)).eq_or_lt with he|hp
    · exact he.symm
    classical
    obtain ⟨x,hx⟩ := hb
    obtain ⟨ha,he⟩ := mem_filter.mp hx
    have hh := valid_prefix hq hs hp
    exact False.elim (hh.no_star (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_toFinset.mp ha))) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      (List.mem_cons_self ..) he)
  change L.mass (z::y::a) / L.mass (y::a) = 0
  rw [hz,zero_div]

theorem blocked_term (hq : 1 < q) (hs : 0 < overlapSum (grid n) (layer (grid n) k) r q)
    {a : List (Letter n)} (ha : 0 < (gridLaw hq hs).mass a)
    (H : Step (alphabet (grid n)) ((gridLaw hq hs).nextProb a)
      (fun y => (gridLaw hq hs).nextProb (y::a))) (c : Letter n → ℝ)
    (y z : Letter n) (hy : y ∈ alphabet (grid n)) (hz : z ∈ alphabet (grid n))
    (hc : 0 ≤ c z) :
    let L := gridLaw hq hs
    let p := L.nextProb a
    p y * p z * c z * (a.map (indicator y z)).sum ≤
      p y * (c z * D (L.nextProb (y::a) z) (p z)) := by
  let L := gridLaw hq hs
  let p := L.nextProb a
  dsimp only
  rw [blocker_count a (valid_prefix hq hs ha).1]
  rcases (H.nn y hy).eq_or_lt with h|h
  · simp only [← h,zero_mul,le_refl]
  have hv : Valid (y::a) := by
    apply valid_prefix hq hs
    by_contra! hzero
    have hh := le_antisymm hzero (L.nn _)
    exact h.ne' (by rw [PrefixLaw.nextProb,hh,zero_div])
  by_cases hb : (blockers a y z).Nonempty
  · have h1 : (blockers a y z).card = 1 :=
      le_antisymm (single_blocker hv z) (card_pos.mpr hb)
    rw [forced_zero hq hs hb,h1,D,Nat.cast_one,zero_mul,sub_zero,zero_add]
    exact le_of_eq (by ring)
  · rw [not_nonempty_iff_eq_empty.mp hb,card_empty,Nat.cast_zero,mul_zero]
    exact mul_nonneg h.le (mul_nonneg hc (D_nonneg (H.next_nn y hy h z hz) (H.nn z hz)
      (H.support y hy h z hz)))

end
end RandomGrid.Tagged
