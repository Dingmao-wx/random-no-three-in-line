import RandomGrid.Residue
import RandomGrid.Slice
import RandomGrid.Assign

/-! Lift an integer solution on a translated level to the continuous
line. Nonzero values of an interior density force genuine grid sites. -/
namespace RandomGrid.Directions
open Real MeasureTheory Set
noncomputable section

def rawCentre (n : ℕ) (t : ℤ) := (2*(t:ℝ)+1)/n-1

variable {n : ℕ} {δ : ℝ} {d : Normal n δ} {k : ℕ} {t w : ℤ}

theorem raw_mem (hn : 0 < n) (ht : rawCentre n t ∈ Icc (-1:ℝ) 1) :
    ∃ i : Fin n, (i.val:ℤ) = t := by
  have hp : (0:ℝ) < n := by positivity
  unfold rawCentre at ht
  have ha := (le_div_iff₀ hp).mp (show 0 ≤ (2*(t:ℝ)+1)/n by linarith [ht.1])
  have hb := (div_le_iff₀ hp).mp (show (2*(t:ℝ)+1)/n ≤ 2 by linarith [ht.2])
  rw [zero_mul] at ha
  have h₁ : 0 ≤ 2*t+1 := by exact_mod_cast ha
  have h₂ : 2*t+1 ≤ 2*(n:ℤ) := by exact_mod_cast hb
  exact ⟨⟨t.toNat,by omega⟩,by simp; omega⟩

theorem raw_ray (d : Normal n δ) (hn : 0 < n) (t w : ℤ) :
    ray d.1 (place d.1 (rawCentre n t) (rawCentre n w)) (slopeY d) =
      levelZ n (high d) (low d) (base d).a (base d).b (major d*t+minor d*w) := by
  have hm : 0 < (high d:ℝ)+low d := by have := high_pos d; positivity
  rcases d with ⟨⟨s,m⟩,p⟩
  cases s <;> cases m <;>
    simp only [ray,form,place,rawCentre,slopeY,normalY,base,major,minor,levelZ,
      PrimitiveLine.labelled,Bool.false_eq_true,if_false,if_true,high,low] at * <;>
    push_cast <;> field_simp <;> ring

theorem solves.point (hs : solves d k t w) (hn : 0 < n) :
    sectionPoint d.1 (slopeY d) (location d k) (rawCentre n w) =
    place d.1 (rawCentre n t) (rawCentre n w) := by
  have he := raw_ray d hn t w
  unfold solves at hs
  rw [hs] at he
  change _ = location d k at he
  have hw : free d.1 (place d.1 (rawCentre n t) (rawCentre n w)) = rawCentre n w := by
    unfold place free
    split <;> rfl
  rw [← he]
  simpa only [hw] using section_ray d.1 (slope_range d)
    (place d.1 (rawCentre n t) (rawCentre n w))

def site (l : Label) (t w : Fin n) : Point n := if l.1 then (w,t) else (t,w)
def independent (l : Label) (x : Point n) : Fin n := if l.1 then x.1 else x.2
def dependent (l : Label) (x : Point n) : Fin n := if l.1 then x.2 else x.1

theorem site_embed (l : Label) (t w : Fin n) :
    embed (site l t w) = place l (rawCentre n t.val) (rawCentre n w.val) := by
  unfold embed site place
  split <;> simp [rawCentre,centre]

theorem site_solves (d : Normal n δ) (k : ℕ) (x : Point n) :
    (encode ⟨d,k⟩).value x = (encode ⟨d,k⟩).level ↔
      solves d k (dependent d.1 x).val (independent d.1 x).val := by
  unfold solves major minor dependent independent PrimitiveLine.value encode
  split <;> simp [add_comm]

end
end RandomGrid.Directions
