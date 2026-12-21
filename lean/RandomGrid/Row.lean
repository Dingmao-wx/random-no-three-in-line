import RandomGrid.StrandSum
import RandomGrid.RawSite

/-! Match the nonzero terms of a progression to actual grid sites.
Missing lattice lines require no exception. -/
namespace RandomGrid.Directions
open Real MeasureTheory Finset
noncomputable section

variable {n : ℕ} {δ : ℝ} {d : Normal n δ} {k r : ℕ}

def lineSites (d : Normal n δ) (k : ℕ) : Finset (Point n) :=
  univ.filter (fun x => (encode ⟨d,k⟩).value x = (encode ⟨d,k⟩).level)

def rankInRow (d : Normal n δ) (x : Point n) := (independent d.1 x).val / high d

theorem mem_row {x : Point n} : x ∈ lineSites d k ↔
    solves d k (dependent d.1 x).val (independent d.1 x).val := by
  rw [lineSites,mem_filter,and_iff_right (mem_univ _),site_solves]

theorem coordinates_site (l : Label) (t w : Fin n) :
    dependent l (site l t w) = t ∧ independent l (site l t w) = w := by
  unfold dependent independent site
  split <;> exact ⟨rfl,rfl⟩

theorem site_coordinates (l : Label) (x : Point n) :
    site l (dependent l x) (independent l x) = x := by
  unfold dependent independent site
  split <;> rfl

def Residue (d : Normal n δ) (k r : ℕ) :=
  ∀ w : ℕ, (∃ t : ℤ, solves d k t w) ↔ w % high d = r

theorem Residue.index (h : Residue d k r) {x : Point n} (hx : x ∈ lineSites d k) :
    r + rankInRow d x*high d = (independent d.1 x).val := by
  have he := (h _).mp ⟨_,mem_row.mp hx⟩
  rw [← he,rankInRow,mul_comm,Nat.mod_add_div]

theorem Residue.injective (h : Residue d k r) :
    Set.InjOn (rankInRow d) ↑(lineSites d k) := by
  intro x hx y hy he
  have hw := h.index hx
  rw [he,h.index hy] at hw
  have hew := Fin.ext hw
  have h₁ := mem_row.mp hx
  have h₂ := mem_row.mp hy
  rw [hew] at h₂
  have ht := mul_left_cancel₀ (major_ne d) (add_right_cancel (h₁.trans h₂.symm))
  have he' : dependent d.1 x = dependent d.1 y := Fin.ext (by exact_mod_cast ht)
  exact (site_coordinates d.1 x).symm.trans (by rw [he',← hew,site_coordinates])

theorem strand_raw (n h r i : ℕ) :
    strandNode n h r i = rawCentre n ((r+i*h:ℕ):ℤ) := by
  simp [strandNode,rawCentre]

variable {μ : Measure Box} {f : Plane → ℝ}

theorem Interior.row_sum (hf : Interior μ f) (hr : r < high d) (hh : high d ≤ n)
    (h : Residue d k r) :
    (∑ x ∈ lineSites d k, 4*f (embed x)/(1-slopeY d)) =
      ∑ i ∈ range (strand n (high d) r),
        slice f d.1 (slopeY d) (location d k) (strandNode n (high d) r i) := by
  have hn := (high_pos d).trans_le hh
  refine sum_of_injOn (rankInRow d) h.injective ?_ ?_ ?_
  · intro x hx
    exact mem_range.mpr ((strand_iff hr hh).mpr (by rw [h.index hx]; exact Fin.isLt _))
  · intro i hi hmiss
    let w : Fin n := ⟨r+i*high d,(strand_iff hr hh).mp (mem_range.mp hi)⟩
    obtain ⟨t,ht⟩ := (h w.val).mpr (by
      change (r+i*high d) % high d = r
      rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hr])
    have he : strandNode n (high d) r i = rawCentre n w.val := strand_raw _ _ _ _
    rw [slice,he,ht.point hn]
    suffices f (place d.1 (rawCentre n t) (rawCentre n w.val)) = 0 by rw [this]; simp
    apply Classical.byContradiction
    intro hne
    have hm := hf.mem_square hne
    have hu : rawCentre n t ∈ Set.Icc (-1:ℝ) 1 := by
      unfold place at hm
      split at hm
      · exact hm.2
      · exact hm.1
    obtain ⟨u,hu⟩ := raw_mem hn hu
    apply hmiss
    refine ⟨site d.1 u w,mem_row.mpr ?_,?_⟩
    · rw [(coordinates_site _ _ _).1,(coordinates_site _ _ _).2,hu]
      exact ht
    · rw [rankInRow,(coordinates_site _ _ _).2]
      change (r+i*high d)/high d = i
      rw [Nat.add_mul_div_right _ _ (high_pos d),Nat.div_eq_of_lt hr,zero_add]
  · intro x hx
    rw [slice,strand_raw,h.index hx,(mem_row.mp hx).point hn,← site_embed,site_coordinates]

end
end RandomGrid.Directions
