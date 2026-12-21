import RandomGrid.Reachable

/-! No live site is collinear with two earlier successes. This is
a pathwise assertion, independent of all moment estimates. -/
namespace RandomGrid.Scan.Params
open Finset Real Coupling
noncomputable section
open scoped Classical
variable {n : ℕ} {c : Params n} {s : State n} {i x y z : Point n} {b : Bool}

theorem safe_before (h : c.safe (c.next i s b)) : c.safe s := by
  by_contra hs
  have hp : c.probability i s = 0 := if_neg (fun hh => hs hh.2.1)
  exact hs (by simpa only [safe,next,hp,zero_div,ite_self,add_zero] using h)

theorem live_before (h : c.live (c.next i s b) x) : c.live s x := by
  have ht := safe_before h.2.1
  by_contra hh
  have h₀ : ¬ c.changes s i x := fun hu => hh hu.2.1
  have hz : (c.next i s b).Z x = s.Z x := if_neg h₀
  have hx := h.2.2.2
  rw [hz] at hx
  exact hh ⟨fun he => h.1 (mem_insert_of_mem he),ht,h.2.2.1,hx⟩

theorem no_prior (h : c.live (c.next i s true) x) :
    ¬ occupied s (joinDir x i) i := by
  intro hu
  have he : x ≠ i := fun hh => h.1 (mem_insert.mpr (Or.inl hh))
  have hc : c.changes s i x := ⟨he,live_before h,hu⟩
  have hp := h.2.2.2.1
  simp [next,hc,update] at hp

theorem Reached.unique (hs : c.Reached s) (hx : c.live s x) (d : Dir n)
    (hy : y ∈ s.wins) (hz : z ∈ s.wins)
    (h₁ : key d y = key d x) (h₂ : key d z = key d x) : y = z := by
  induction hs with
  | start => exact False.elim (not_mem_empty _ hy)
  | @advance s i b h _ _ ih =>
    have hu := live_before hx
    cases b
    · exact ih hu hy hz
    · have hm (w : Point n) (hw : w ∈ s.wins) (ha : key d w = key d x)
          (hi : key d i = key d x) : False := by
        have he : x ≠ i := fun hh => hx.1 (mem_insert.mpr (Or.inl hh))
        apply no_prior hx
        rw [join_eq he hi.symm]
        exact ⟨w,hw,ha.trans hi.symm⟩
      change y ∈ insert i s.wins at hy
      change z ∈ insert i s.wins at hz
      rcases mem_insert.mp hy with hy|hy <;> rcases mem_insert.mp hz with hz|hz
      · exact hy.trans hz.symm
      · exact False.elim (hm z hz h₂ (hy ▸ h₁))
      · exact False.elim (hm y hy h₁ (hz ▸ h₂))
      · exact ih hu hy hz

theorem Reached.unblocked (hs : c.Reached s) (hx : c.live s x)
    (hy : y ∈ s.wins) (hz : z ∈ s.wins) (hne : y ≠ z) : det y z x ≠ 0 := by
  intro h
  have he := (key_iff_collinear hne (joined y z)).mpr h
  exact hne (hs.unique hx _ hy hz he ((joined y z).symm.trans he))

theorem Reached.legal (hs : c.Reached s) : Legal s.wins := by
  induction hs with
  | start => exact legal_empty n
  | @advance s i b h _ hb ih =>
    cases b
    · exact ih
    · have hi := (c.probability_pos i s).mp (hb rfl)
      change Legal (insert i s.wins)
      intro x hx y hy z hz hxy hyz hxz
      rcases mem_insert.mp hx with rfl|hxw
      · have hy' := (mem_insert.mp hy).resolve_left hxy.symm
        have hz' := (mem_insert.mp hz).resolve_left hxz.symm
        have he := h.unblocked hi hy' hz' hyz
        intro hd
        apply he
        unfold det at *
        linarith
      rcases mem_insert.mp hy with rfl|hyw
      · have hz' := (mem_insert.mp hz).resolve_left hyz.symm
        have he := h.unblocked hi hxw hz' hxz
        intro hd
        apply he
        unfold det at *
        linarith
      rcases mem_insert.mp hz with rfl|hzw
      · exact h.unblocked hi hxw hyw hxy
      · exact ih x hxw y hyw z hzw hxy hyz hxz

theorem outputs_legal (c : Params n) (t : State n)
    (ht : c.process.Reach (order n) (initial n) t) : t.wins ∈ outputs (grid n) :=
  mem_outputs.mpr ⟨subset_univ _,(c.stable.terminal c.ready ht).state.legal⟩

def output (c : Params n) : Law (grid n) :=
  c.process.law (order n) (initial n) State.wins c.outputs_legal

theorem entropy_score (c : Params n) :
    c.process.run (order n) (initial n) State.score ≤ c.output.entropy :=
  Process.information c.outputs_legal (coding c.ready) rfl

end
end RandomGrid.Scan.Params
