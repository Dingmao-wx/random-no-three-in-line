import WitnessProducts

/-! Avoidance of finite hypergraphs of arbitrary ranks. -/
namespace Conditioning.Decouple
open Finset Real
noncomputable section

variable {α : Type*} [DecidableEq α] {v D S T : Finset α} {x y : α} {p : ℝ}
variable {f g : Finset α → ℝ}

open scoped Classical

def test (P : Finset α → Prop) (s : Finset α) : ℝ := if P s then 1 else 0

def prob (p : ℝ) (v : Finset α) (P : Finset α → Prop) := avg p v (test P)

omit [DecidableEq α] in
theorem test_pos (P : Finset α → Prop) (s : Finset α) : 0 ≤ test P s := by
  unfold test
  split <;> norm_num

omit [DecidableEq α] in
theorem prob_sum (p : ℝ) (v : Finset α) (P : Finset α → Prop) [DecidablePred P] :
    prob p v P = ∑ s ∈ v.powerset.filter P, bernWeight v p s := by
  rw [prob,avg,sum_filter]
  apply sum_congr rfl
  intro s _
  by_cases h : P s <;> simp [test,h]

omit [DecidableEq α] in
theorem all_test {ι : Type*} (I : Finset ι) (P : ι → Finset α → Prop) (s : Finset α) :
    test (fun u => ∀ i ∈ I, P i u) s = ∏ i ∈ I, test (P i) s := by
  by_cases h : ∀ i ∈ I, P i s
  · rw [test,if_pos h]
    exact (prod_eq_one fun _ hi => if_pos (h _ hi)).symm
  · rw [test,if_neg h]
    push_neg at h
    obtain ⟨i,hi,h⟩ := h
    exact (prod_eq_zero hi (show test (P i) s = 0 from if_neg h)).symm

def link (H : Finset (Finset α)) (x : α) :=
  (H.filter fun e => x ∈ e).image fun e => e.erase x

variable {H K : Finset (Finset α)}

omit [DecidableEq α] in
theorem avoid_anti (H : Finset (Finset α)) : Antitone (test (Legal H)) := by
  intro s t h
  by_cases ht : Legal H t
  · have hs : Legal H s := fun e he hs => ht e he (hs.trans h)
    simp [test,ht,hs]
  · rw [test,if_neg ht]
    exact test_pos ..

theorem avoid_support (H : Finset (Finset α)) : Supports (test (Legal H)) (link H) := by
  apply support_of_loss (test_pos _)
  intro x s h
  have hs : Legal H s := by
    by_contra he
    rw [test,if_neg he] at h
    exact (not_lt.mpr (test_pos ..)) h
  have ht : ¬ Legal H (insert x s) := by
    intro he
    simp [put,test,he,hs] at h
  unfold Legal at ht
  push_neg at ht
  obtain ⟨e,he,het⟩ := ht
  have hx : x ∈ e := by
    by_contra hh
    exact hs _ he (fun y hy => (mem_insert.mp (het hy)).resolve_left fun h => hh (h ▸ hy))
  exact ⟨e.erase x,mem_image_of_mem _ (mem_filter.mpr ⟨he,hx⟩),fun y hy =>
    (mem_insert.mp (het (mem_erase.mp hy).2)).resolve_left (mem_erase.mp hy).1⟩

theorem link_sum {β : Type*} [AddCommMonoid β] (H : Finset (Finset α)) (x : α)
    (f : Finset α → β) :
    (∑ U ∈ link H x, f U) = ∑ e ∈ H.filter (fun e => x ∈ e), f (e.erase x) := by
  unfold link
  apply sum_image
  intro e he b hb h
  exact (insert_erase (mem_filter.mp he).2).symm.trans
    ((congrArg (insert x) h).trans (insert_erase (mem_filter.mp hb).2))

def edgeCost (p : ℝ) (v : Finset α) (H K : Finset (Finset α)) :=
  ∑ e ∈ H, ∑ b ∈ K, ((v ∩ (e ∩ b)).card:ℝ) * p^(e ∪ b).card / (1-p)

theorem local_cost (p : ℝ) (H K : Finset (Finset α)) (x : α) :
    p/(1-p)*loadAt p (link H x) (link K x) =
      ∑ e ∈ H, ∑ b ∈ K, if x ∈ e ∩ b then p^(e ∪ b).card / (1-p) else 0 := by
  rw [loadAt,link_sum,mul_sum,sum_filter]
  apply sum_congr rfl
  intro e _
  by_cases he : x ∈ e
  · rw [if_pos he,link_sum,mul_sum,sum_filter]
    apply sum_congr rfl
    intro b _
    by_cases hb : x ∈ b
    · rw [if_pos hb,if_pos (mem_inter.mpr ⟨he,hb⟩),
        show e.erase x ∪ b.erase x = (e ∪ b).erase x by ext; simp; tauto,
        ← card_erase_add_one (mem_union.mpr (Or.inl he) : x ∈ e ∪ b),pow_succ]
      ring
    · simp [hb]
  · simp [he]

theorem link_cost (p : ℝ) (v : Finset α) (H K : Finset (Finset α)) :
    budget p v (link H) (link K) = edgeCost p v H K := by
  unfold budget edgeCost
  simp_rw [local_cost]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [← sum_filter,show v.filter (fun x => x ∈ e ∩ b) = v ∩ (e ∩ b) by ext; simp,
    sum_const,nsmul_eq_mul,mul_div_assoc]

theorem hypergraph_compare {ι : Type*} [DecidableEq ι] (v : Finset α) (I : Finset ι)
    (H : ι → Finset (Finset α)) (hp : 0 ≤ p) (hu : p < 1) :
    (∏ i ∈ I, prob p v (Legal (H i))) ≤ prob p v (fun s => ∀ i ∈ I, Legal (H i) s) ∧
    prob p v (fun s => ∀ i ∈ I, Legal (H i) s) ≤
      Real.exp (pairSum I (fun i j => edgeCost p v (H i) (H j))) *
        ∏ i ∈ I, prob p v (Legal (H i)) := by
  have he : test (fun s => ∀ i ∈ I, Legal (H i) s) =
      fun s => ∏ i ∈ I, test (Legal (H i)) s := funext (all_test I (fun i => Legal (H i)))
  have h := compare_many v I hp hu (fun i _ => test_pos (Legal (H i)))
    (fun i _ => avoid_anti (H i)) (fun i _ => avoid_support (H i))
  simp only [totalCost,link_cost] at h
  simpa only [prob,he] using h

end
end Conditioning.Decouple
