import HypergraphComparison

/-! Forcing a finite set of sites and retaining an arbitrary family of decreasing constraints. -/
namespace Conditioning.Decouple
open Finset Real
noncomputable section

variable {α : Type*} [DecidableEq α] {v D S T : Finset α} {x y : α} {p : ℝ}
variable {f g : Finset α → ℝ}

theorem force_one (hx : x ∈ v) (p : ℝ) (f : Finset α → ℝ) :
    avg p v (mark {x} f) = p * avg p v (put x f) := by
  have hz : avg p (v.erase x) (mark {x} f) = 0 := by
    rw [← avg_const p 0 (v.erase x)]
    apply avg_congr
    intro s hs
    have h : x ∉ s := fun h => not_mem_erase _ _ (hs h)
    simp [mark,h]
  have he : put x (put x f) = put x f := by funext s; simp [put]
  rw [← insert_erase hx,avg_insert (not_mem_erase x v),avg_insert (not_mem_erase x v) p (put x f),
    hz,mark_put,he]
  ring

theorem force (h : S ⊆ v) (p : ℝ) (f : Finset α → ℝ) :
    avg p v (mark S f) = p^S.card * avg p v (fun s => f (S ∪ s)) := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    rw [show mark ∅ f = f by funext s; simp [mark]]
    simp
  | @insert x S hx ih =>
    obtain ⟨hxv,hs⟩ := insert_subset_iff.mp h
    have he : put x (mark S f) = mark S (put x f) := by
      funext s
      have hh : S ⊆ insert x s ↔ S ⊆ s := by
        refine ⟨fun h y hy => (mem_insert.mp (h hy)).resolve_left ?_,fun h => h.trans (subset_insert ..)⟩
        exact fun h => hx (h ▸ hy)
      simp only [put,mark,hh]
    rw [mark_insert,force_one hxv,he,ih hs,card_insert_of_not_mem hx,pow_succ',mul_assoc]
    simp [put]

def clear (S : Finset α) := test (fun t => Disjoint S t)

theorem clear_anti (S : Finset α) : Antitone (clear S) := by
  intro s t h
  by_cases ht : Disjoint S t
  · simp [clear,test,ht,ht.mono_right h]
  · simp only [clear,test,if_neg ht]
    split <;> norm_num

theorem clear_mass (h : S ⊆ v) (p : ℝ) : avg p v (clear S) = (1-p)^S.card := by
  induction S using Finset.induction_on with
  | empty =>
    rw [show clear (∅ : Finset α) = fun _ => 1 by funext s; simp [clear,test],avg_const]
    simp
  | @insert x S hx ih =>
    obtain ⟨hxv,hs⟩ := insert_subset_iff.mp h
    have he : clear (insert x S) = fun s => clear S s - mark {x} (clear S) s := by
      funext s
      by_cases hy : x ∈ s <;> simp [clear,test,mark,disjoint_insert_left,hy]
    have hh : put x (clear S) = clear S := by
      funext s
      simp [put,clear,test,disjoint_insert_right,hx]
    rw [he,show avg p v (fun s => clear S s - mark {x} (clear S) s) =
      avg p v (clear S) - avg p v (mark {x} (clear S)) by simp [avg,mul_sub,sum_sub_distrib],
      force_one hxv,hh,ih hs,card_insert_of_not_mem hx,pow_succ]
    ring

theorem forced_bounds (hs : S ⊆ v) (ht : T ⊆ v) (hp : 0 ≤ p) (hu : p ≤ 1)
    (hf : ∀ s, 0 ≤ f s) (hm : Antitone f)
    (h : ∀ s, Disjoint T s → f s ≤ f (S ∪ s)) :
    p^S.card * ((1-p)^T.card * avg p v f) ≤ avg p v (mark S f) ∧
    avg p v (mark S f) ≤ p^S.card * avg p v f := by
  rw [force hs]
  refine ⟨mul_le_mul_of_nonneg_left ?_ (by positivity),
    mul_le_mul_of_nonneg_left (avg_mono hp hu (fun s _ => hm subset_union_right)) (by positivity)⟩
  rw [← clear_mass ht]
  refine (harris v hp hu (clear_anti T) hm).trans (avg_mono hp hu ?_)
  intro s _
  by_cases he : Disjoint T s
  · simpa [clear,test,he] using h s he
  · simpa [clear,test,he] using hf (S ∪ s)

theorem forced_many {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (hs : S ⊆ v) (ht : T ⊆ v) (hp : 0 ≤ p) (hu : p < 1)
    {a : ι → Finset α → ℝ} {W : ι → α → Finset (Finset α)}
    (ha : ∀ i ∈ I, ∀ s, 0 ≤ a i s) (hm : ∀ i ∈ I, Antitone (a i))
    (hW : ∀ i ∈ I, Supports (a i) (W i))
    (h : ∀ s, Disjoint T s → (∏ i ∈ I, a i s) ≤ ∏ i ∈ I, a i (S ∪ s)) :
    p^S.card * ((1-p)^T.card * ∏ i ∈ I, avg p v (a i)) ≤
      avg p v (mark S (fun s => ∏ i ∈ I, a i s)) ∧
    avg p v (mark S (fun s => ∏ i ∈ I, a i s)) ≤
      p^S.card * (Real.exp (totalCost p v I W) * ∏ i ∈ I, avg p v (a i)) := by
  have hq := sub_pos.mpr hu
  have hb := forced_bounds hs ht hp hu.le (f := fun s => ∏ i ∈ I, a i s)
    (fun _ => prod_nonneg (fun i hi => ha i hi _))
    (fun _ _ hh => prod_le_prod (fun i hi => ha i hi _) (fun i hi => hm i hi hh)) h
  have hc := compare_many v I hp hu ha hm hW
  exact ⟨(mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc.1 (by positivity))
    (by positivity)).trans hb.1,hb.2.trans (mul_le_mul_of_nonneg_left hc.2 (by positivity))⟩

end
end Conditioning.Decouple
