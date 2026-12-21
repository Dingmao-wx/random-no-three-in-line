import RandomGrid.Symmetric

/-! Uniformly order each member of an arbitrary finite family. -/
namespace RandomGrid.Tagged
open Finset Real
noncomputable section
variable {ι α : Type*} [DecidableEq ι]

def orders (X : Finset ι) := X.toList.permutations.toFinset

theorem mem_orders {a : List ι} {X : Finset ι} :
    a ∈ orders X ↔ a.Perm X.toList := by simp [orders,List.mem_permutations]

theorem orders_card (X : Finset ι) : (orders X).card = X.card.factorial := by
  rw [orders,List.toFinset_card_of_nodup (List.nodup_permutations _ X.nodup_toList),
    List.length_permutations,length_toList]

theorem orders_set {a : List ι} {X : Finset ι} (ha : a ∈ orders X) :
    a.toFinset = X := by
  ext x
  simp only [List.mem_toFinset,(mem_orders.mp ha).mem_iff,mem_toList]

structure OrderData (s : Finset ι) (k : ℕ) (I : Finset α) where
  sets : α → Finset ι
  w : α → ℝ
  sub : ∀ i ∈ I, sets i ⊆ s
  size : ∀ i ∈ I, (sets i).card = k
  inj : Set.InjOn sets I
  nn : ∀ i ∈ I, 0 ≤ w i
  total : ∑ i ∈ I, w i = 1

namespace OrderData
variable {s : Finset ι} {k : ℕ} {I : Finset α} (A : OrderData s k I)

def atom (a : List ι) :=
  ∑ i ∈ I, if a ∈ orders (A.sets i) then A.w i / k.factorial else 0

theorem order_sub (i : α) (hi : i ∈ I) : orders (A.sets i) ⊆ words s k := by
  intro a ha
  rw [mem_words]
  have hh := mem_orders.mp ha
  refine ⟨hh.length_eq.trans ((length_toList _).trans (A.size i hi)),?_⟩
  exact fun x hx => A.sub i hi (mem_toList.mp (hh.mem_iff.mp hx))

theorem atom_eq (i : α) (hi : i ∈ I) {a : List ι} (ha : a ∈ orders (A.sets i)) :
    A.atom a = A.w i / k.factorial := by
  classical
  rw [atom,sum_eq_single_of_mem i hi,if_pos ha]
  intro j hj hji
  exact if_neg (fun hj' => hji (A.inj hj hi ((orders_set hj').symm.trans (orders_set ha))))

theorem expand (f : List ι → ℝ) :
    (∑ a ∈ words s k, A.atom a * f a) =
      ∑ i ∈ I, ∑ a ∈ orders (A.sets i), A.w i / (k.factorial:ℝ) * f a := by
  unfold atom
  simp only [sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [← sum_filter]
  have he : (words s k).filter (fun a => a ∈ orders (A.sets i)) = orders (A.sets i) := by
    ext a
    exact mem_filter.trans ⟨And.right, fun ha => ⟨A.order_sub i hi ha,ha⟩⟩
  rw [he]

theorem expand_constant (f : List ι → ℝ) (g : α → ℝ)
    (he : ∀ i ∈ I, ∀ a ∈ orders (A.sets i), f a = g i) :
    (∑ a ∈ words s k, A.atom a * f a) = ∑ i ∈ I, A.w i * g i := by
  rw [A.expand]
  apply sum_congr rfl
  intro i hi
  have hp : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  refine (sum_congr rfl (fun a ha => congrArg (fun z => A.w i / k.factorial * z)
    (he i hi a ha))).trans ?_
  rw [sum_const, nsmul_eq_mul, orders_card, A.size i hi,← mul_assoc,mul_div_cancel₀ _ hp.ne']

def ordered : SymmetricLaw s k where
  prob := A.atom
  nn := by
    intro a
    apply sum_nonneg
    intro i hi
    split
    · exact div_nonneg (A.nn i hi) (Nat.cast_nonneg _)
    · exact le_rfl
  total := by
    simpa only [mul_one,A.total] using A.expand_constant (fun _ => 1) (fun _ => 1)
      (fun _ _ _ _ => rfl)
  perm := by
    intro a b hab
    apply sum_congr rfl
    intro i _
    have he : a ∈ orders (A.sets i) ↔ b ∈ orders (A.sets i) := by
      rw [mem_orders,mem_orders]
      exact ⟨fun h => hab.symm.trans h,fun h => hab.trans h⟩
    simp only [he]

theorem entropy_order :
    A.ordered.toPrefix.entropy k = (∑ i ∈ I, entropyTerm (A.w i)) + log (k.factorial:ℝ) := by
  rw [A.ordered.entropy_eq]
  change (∑ a ∈ words s k, entropyTerm (A.atom a)) = _
  have he := A.expand_constant (fun a => -log (A.atom a))
    (fun i => -log (A.w i / k.factorial)) (fun i hi a ha => by simp only [A.atom_eq i hi ha])
  simp only [mul_neg] at he
  unfold entropyTerm
  rw [he]
  have hh : log (k.factorial:ℝ) = ∑ i ∈ I, A.w i * log (k.factorial:ℝ) := by
    rw [← sum_mul,A.total,one_mul]
  conv_rhs => rhs; rw [hh]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rcases (A.nn i hi).eq_or_lt with hz|hz
  · simp [← hz]
  rw [log_div hz.ne' (by exact_mod_cast (Nat.factorial_pos k).ne')]
  ring

end OrderData
end
end RandomGrid.Tagged
