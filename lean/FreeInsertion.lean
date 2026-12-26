import ForcedComparison

/-! A regional size-bias identity with a label unchanged by free insertions. -/
namespace Conditioning.Stein
open Finset Real Filter Topology Decouple
noncomputable section
variable {α β : Type*} [DecidableEq α] [Fintype α]
  (H : Finset (Finset α)) (R : Finset α)
  {p μ : ℝ} {L : Finset α → β}

def number (s : Finset α) := (R ∩ iso H s).card
def remainder (s : Finset α) := s \ (R ∩ iso H s)
def Invariant (L : Finset α → β) :=
  ∀ s x, x ∈ R → x ∈ iso H (insert x s) → L (insert x s) = L s
def eligible (x : α) (s : Finset α) : ℝ := if x ∈ iso H (insert x s) then 1 else 0
def potential (p : ℝ) (s : Finset α) := ∑ x ∈ R, p * eligible H x s

omit [Fintype α] in
theorem insert_core {s : Finset α} {x : α} (hf : x ∈ iso H (insert x s)) :
    core H (insert x s) = core H s := by
  refine Subset.antisymm ?_ (core_mono H (subset_insert ..))
  intro y hy
  obtain ⟨_,e,he,hs,hy⟩ := mem_filter.mp hy
  have hn : x ∉ e := fun hx => (mem_sdiff.mp hf).2 (edge_sub H he hs hx)
  exact edge_sub H he (fun z hz => (mem_insert.mp (hs hz)).resolve_left fun h =>
    hn (h ▸ hz)) hy

omit [Fintype α] in
theorem insert_iso {s : Finset α} {x : α} (hf : x ∈ iso H (insert x s)) :
    iso H (insert x s) = insert x (iso H s) := by
  have hn : x ∉ core H s := by rw [← insert_core H hf]; exact (mem_sdiff.mp hf).2
  rw [iso,iso,insert_core H hf]
  ext y
  by_cases h : y = x <;> simp [h,hn]

omit [Fintype α] in
theorem insert_number {s : Finset α} {x : α} (hr : x ∈ R)
    (hf : x ∈ iso H (insert x s)) (hn : x ∉ s) :
    number H R (insert x s) = number H R s + 1 := by
  have he : R ∩ iso H (insert x s) = insert x (R ∩ iso H s) := by
    rw [insert_iso H hf]
    ext y
    by_cases h : y = x <;> simp [h,hr]
  rw [number,number,he,card_insert_of_not_mem]
  exact fun h => hn (mem_sdiff.mp (mem_inter.mp h).2).1

omit [Fintype α] in
theorem remainder_invariant : Invariant H R (remainder H R) := by
  intro s x hr hf
  rw [remainder,remainder,insert_iso H hf]
  ext y
  by_cases h : y = x
  · subst y
    by_cases hx : x ∈ s
    · rw [insert_eq_of_mem hx] at hf
      simp [hr,hf]
    · simp [hr,hx]
  · simp [h]

omit [Fintype α] in
theorem core_invariant : Invariant H R (core H) :=
  fun _ _ _ hf => insert_core H hf

omit [Fintype α] in
theorem outside_invariant {U : Finset α} (hu : Disjoint R U) :
    Invariant H R (number H U) := by
  intro s x hr hf
  have hn := disjoint_left.mp hu hr
  rw [number,number,insert_iso H hf]
  congr 1
  ext y
  by_cases h : y = x <;> simp [h,hn]

theorem sum_marks (p : ℝ) (g : Finset α → ℝ) :
    avg p univ (fun s => (number H R s:ℝ) * g s) =
      avg p univ (fun s => ∑ x ∈ R, p * eligible H x s * g (insert x s)) := by
  let f (x : α) (s : Finset α) := if x ∈ iso H s then g s else 0
  have he (x : α) : avg p univ (f x) =
      avg p univ (fun s => p * eligible H x s * g (insert x s)) := by
    have hx : mark {x} (f x) = f x := by
      funext s
      by_cases hm : x ∈ s
      · simp [mark,hm]
      · simp [mark,hm,f,iso]
    rw [← hx,force_one (mem_univ x),avg,avg,mul_sum]
    refine sum_congr rfl fun s _ => ?_
    simp only [put,f,eligible]
    split <;> ring
  have ha (s : Finset α) : (number H R s:ℝ)*g s = ∑ x ∈ R, f x s := by
    unfold f
    rw [← sum_filter,show R.filter (fun x => x ∈ iso H s) = R ∩ iso H s by ext; simp,
      sum_const,nsmul_eq_mul,number]
  simp_rw [ha]
  unfold avg
  simp_rw [mul_sum]
  rw [sum_comm,sum_comm (t := R)]
  exact sum_congr rfl fun x _ => he x

theorem size_identity (p : ℝ) (hl : Invariant H R L) (f : β → ℕ → ℝ) :
    avg p univ (fun s => (number H R s:ℝ) * f (L s) (number H R s)) =
    avg p univ (fun s => potential H R p s * f (L s) (number H R s + 1) +
      p * number H R s * (f (L s) (number H R s) - f (L s) (number H R s + 1))) := by
  rw [sum_marks H R p (fun s => f (L s) (number H R s))]
  refine avg_congr p fun s _ => ?_
  rw [potential,sum_mul,mul_comm p (number H R s : ℝ),mul_assoc]
  let b := p * (f (L s) (number H R s) - f (L s) (number H R s + 1))
  have he : (number H R s:ℝ) * b = ∑ x ∈ R, if x ∈ iso H s then b else 0 := by
    rw [← sum_filter,show R.filter (fun x => x ∈ iso H s) = R ∩ iso H s by ext; simp,
      sum_const,nsmul_eq_mul,number]
  rw [he,← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  by_cases hs : x ∈ s
  · rw [insert_eq_of_mem hs,eligible,insert_eq_of_mem hs]
    unfold b
    split <;> ring
  · have hn : x ∉ iso H s := fun h => hs (mem_sdiff.mp h).1
    rw [if_neg hn,add_zero,eligible]
    split
    · rename_i hf
      rw [hl _ _ hx hf,insert_number H R hx hf hs]
    · ring

theorem mean_identity (p : ℝ) :
    avg p univ (fun s => (number H R s:ℝ)) = avg p univ (potential H R p) := by
  simpa using size_identity H R p (core_invariant H R) (fun _ _ => 1)

end
end Conditioning.Stein
