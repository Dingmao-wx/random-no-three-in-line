import SliceAverage

/-! Exact activation probability for one attainable label and the uniform pool moment. -/
namespace SliceLaw
open Finset SliceTree
noncomputable section
open scoped Classical
variable {α β : Type*} [DecidableEq α]

def rho (l a q s : ℕ) : ℝ :=
  (l.choose a : ℝ)⁻¹ * (↑((l-s-q).choose (a-q)) : ℝ)

theorem rho_pos {l a q s : ℕ} (h : a+s ≤ l) (hq : q ≤ a) :
    0 < rho l a q s := by
  exact mul_pos (inv_pos.mpr (pos_choose (by omega))) (pos_choose (by omega))

theorem pad {A R E : Finset α} {s a q : ℕ} (hs : A.card ≤ s) (hER : E ⊆ R)
    (he : E.card ≤ q) (dis : Disjoint A E) (hq : q ≤ a) (h : a+s ≤ R.card) :
    ∃ B T : Finset α, A ∩ R ⊆ B ∧ B ⊆ R ∧ B.card = s ∧
      E ⊆ T ∧ T ⊆ R \ B ∧ T.card = q := by
  have sub : A ∩ R ⊆ R \ E :=
    Finset.subset_sdiff.mpr ⟨inter_subset_right,Disjoint.mono_left inter_subset_left dis⟩
  obtain ⟨B,ab,br,cb⟩ := exists_subsuperset_card_eq sub
    ((card_le_card inter_subset_left).trans hs) (by rw [card_sdiff hER]; omega)
  obtain ⟨v,d⟩ := Finset.subset_sdiff.mp br
  obtain ⟨T,et,tr,ct⟩ := exists_subsuperset_card_eq
    (Finset.subset_sdiff.mpr ⟨hER,d.symm⟩) he (by rw [card_sdiff v]; omega)
  exact ⟨B,T,ab,v,cb,et,tr,ct⟩

theorem activation {A R E : Finset α} {W : Finset (Finset α)} {s a q : ℕ}
    (hs : A.card ≤ s) (hER : E ⊆ R) (he : E.card ≤ q)
    (act : Active A W E) (hq : q ≤ a) (h : a+s ≤ R.card) :
    rho R.card a q s ≤ avg R a (fun D => if Active A W D then 1 else 0) := by
  obtain ⟨B,T,ab,br,cb,et,tr,ct⟩ := pad hs hER he act.1 hq h
  have sub : ((R \ B).powersetCard a).filter (T ⊆ ·) ⊆
      (R.powersetCard a).filter (Active A W) := by
    intro D hd
    obtain ⟨m,t⟩ := mem_filter.mp hd
    obtain ⟨v,c⟩ := mem_powersetCard.mp m
    obtain ⟨u,d⟩ := Finset.subset_sdiff.mp v
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨u,c⟩,?_,hits_mono act.2 (et.trans t)⟩
    exact disjoint_left.mpr fun x hx dx =>
      disjoint_left.mp d dx (ab (mem_inter.mpr ⟨hx,u dx⟩))
  have bound := card_le_card sub
  rw [interval_card tr (ct.le.trans hq),card_sdiff br,cb,ct] at bound
  rw [rho,avg,sum_boole]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr bound) (by positivity)

variable [Fintype β]
def labels (A : β → Finset α) (W : β → Finset (Finset α)) (D : Finset α) : Finset β :=
  univ.filter (fun i => Active (A i) (W i) D)

def possible (A : β → Finset α) (W : β → Finset (Finset α)) (R : Finset α)
    (q : ℕ) : Finset β :=
  univ.filter (fun i => ∃ E ⊆ R, E.card ≤ q ∧ Active (A i) (W i) E)

omit [DecidableEq α] in
@[simp] theorem mem_labels {A : β → Finset α} {W : β → Finset (Finset α)}
    {D : Finset α} {i : β} : i ∈ labels A W D ↔ Active (A i) (W i) D := by
  simp [labels]

theorem pool_moment (A : β → Finset α) (W : β → Finset (Finset α)) (R : Finset α)
    {s a q : ℕ} (hs : ∀ i, (A i).card ≤ s) (hq : q ≤ a) (h : a+s ≤ R.card) :
    ((↑(possible A W R q).card : ℝ) * rho R.card a q s)^q ≤
      avg R a (fun D => ((labels A W D).card : ℝ)^q) := by
  let w := (R.card.choose a : ℝ)⁻¹
  have wp : 0 < w := inv_pos.mpr (pos_choose (by omega))
  have wm : (∑ _D ∈ R.powersetCard a, w) = 1 := by
    rw [sum_const, nsmul_eq_mul, card_powersetCard]
    exact mul_inv_cancel₀ (pos_choose (by omega : a ≤ R.card)).ne'
  let f (i : β) (D : Finset α) : ℝ := if Active (A i) (W i) D then 1 else 0
  unfold avg
  rw [mul_sum]
  refine moment (possible A W R q) (R.powersetCard a) (fun _ => w)
    (fun _ _ => wp.le) wm f (fun D => ((labels A W D).card : ℝ)) ?_
    (fun _ _ => by positivity) _ (rho_pos h hq).le ?_ q
  · intro D _
    simp only [f,sum_boole]
    refine Nat.cast_le.mpr (card_le_card ?_)
    exact fun i hi => mem_labels.mpr (mem_filter.mp hi).2
  · intro i hi
    obtain ⟨E,sub,le,act⟩ := (mem_filter.mp hi).2
    have bd := activation (hs i) sub le act hq h
    rw [avg,mul_sum] at bd
    exact bd

end
end SliceLaw
