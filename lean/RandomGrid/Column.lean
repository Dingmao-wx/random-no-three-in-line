import RandomGrid.LowRisk

/-! Legality limits the cost of a fixed second endpoint to twice
its trial probability. -/
namespace RandomGrid.Scan.Params
open Finset Real
noncomputable section
open scoped Classical
variable {n : ℕ} {c : Params n} {s : State n} {x u i : Point n} {S : Finset (Edge n)}

theorem Reached.two_hits (hs : c.Reached s) (d : Dir n) (x : Point n) :
    (∑ j ∈ through d x, hit s j) ≤ 2 := by
  simp only [hit,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  suffices ((through d x).filter (fun j => j ∈ s.wins)).card ≤ 2 by exact_mod_cast this
  by_contra! ht
  obtain ⟨a,ha,b,hb,f,hf,hab,haf,hbf⟩ := two_lt_card.mp ht
  simp only [mem_filter,mem_through] at ha hb hf
  exact hs.legal a ha.2 b hb.2 f hf.2 hab hbf haf
    (key_collinear (ha.1.trans hb.1.symm) (ha.1.trans hf.1.symm))

def column (S : Finset (Edge n)) (i : Point n) := S.filter (fun e => e.2 = i)

theorem Reached.column_hits (hs : c.Reached s) (hS : S ⊆ pairs x) (i : Point n) :
    ∑ e ∈ column S i, hit s e.1 ≤ 2 := by
  have hi : Set.InjOn (fun e : Edge n => e.1) (↑(column S i) : Set (Edge n)) := by
    intro a ha b hb he
    have ha' : a.2 = i := (mem_filter.mp (show a ∈ column S i from ha)).2
    have hb' : b.2 = i := (mem_filter.mp (show b ∈ column S i from hb)).2
    exact Prod.ext he (ha'.trans hb'.symm)
  have he : (column S i).image Prod.fst ⊆ through (joinDir x i) x := by
    intro j hj
    obtain ⟨e,he,rfl⟩ := mem_image.mp hj
    have hp := in_pairs (hS (mem_filter.mp he).1)
    rw [mem_through,← (mem_filter.mp he).2,← hp.directions.1]
    exact (joined _ _).symm
  have hh := sum_le_sum_of_subset_of_nonneg he (fun j _ _ => hit_nn s j)
  rw [sum_image hi] at hh
  exact hh.trans (hs.two_hits _ _)

theorem Reached.columns_le (hs : c.Reached s) (hS : S ⊆ pairs x)
    (f : Point n → ℝ) (hf : ∀ i, 0 ≤ f i)
    (he : ∀ e ∈ S, e.1 ∈ s.wins → s.trial e.2 ≤ f e.2) :
    ∑ e ∈ S, paid s e ≤ 2*∑ i, f i := by
  rw [← sum_fiberwise S Prod.snd,mul_sum]
  apply sum_le_sum
  intro i _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hs.column_hits hS i) (hf i))
  rw [sum_mul]
  apply sum_le_sum
  intro e hh
  obtain ⟨ha,hb⟩ := mem_filter.mp hh
  rw [paid,← hb]
  by_cases hw : e.1 ∈ s.wins
  · exact mul_le_mul_of_nonneg_left (he e ha hw) (hit_nn _ _)
  · simp [hit,hw]

end
end RandomGrid.Scan.Params
