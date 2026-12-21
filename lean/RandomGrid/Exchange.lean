import RandomGrid.Blockers

/-! The factor i from exchangeability in the blocking argument. -/
namespace RandomGrid.Tagged
open Finset Real
noncomputable section
variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {k : ℕ}

theorem sum_exchange (s : Finset ι) (f : ι → ℝ) (i : ℕ) (w : List ι → ℝ)
    (hp : ∀ a b, List.Perm a b → w a = w b) :
    (∑ a ∈ words s (i+1), w a * (a.map f).sum) =
     ((i:ℝ)+1) * ∑ b ∈ words s i, ∑ x ∈ s, w (x::b) * f x := by
  induction i generalizing w with
  | zero => simp [word_sum,words]
  | succ i ih =>
    rw [word_sum]
    simp only [List.map_cons,List.sum_cons,mul_add,sum_add_distrib,Nat.cast_succ]
    have aux : (∑ b ∈ words s (i+1), ∑ x ∈ s, w (x::b) * (b.map f).sum) =
        ((i:ℝ)+1) * ∑ b ∈ words s (i+1), ∑ x ∈ s, w (x::b) * f x := by
      rw [sum_comm]
      conv_rhs => rw [word_sum, mul_sum]
      have hh (x : ι) := ih (fun b => w (x::b)) (fun a b he => hp _ _ (he.cons x))
      simp_rw [hh]
      rw [← mul_sum, sum_comm]
      rw [mul_sum]
      apply sum_congr rfl
      intro a _
      congr 1
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      rw [hp _ _ (List.Perm.swap _ _ _)]
    rw [aux]
    ring

namespace SymmetricLaw
variable (P : SymmetricLaw s k)

theorem perm_mass {a b : List ι} (he : a.Perm b) : P.toPrefix.mass a = P.toPrefix.mass b := by
  simp only [toPrefix,marginal,he.length_eq]
  apply sum_congr rfl
  intro c _
  exact P.perm _ _ (he.append_left c)

theorem perm_next {a b : List ι} (he : a.Perm b) (x : ι) :
    P.toPrefix.nextProb a x = P.toPrefix.nextProb b x := by
  rw [PrefixLaw.nextProb,PrefixLaw.nextProb,P.perm_mass he,P.perm_mass (he.cons x)]

theorem exchange_expect {i : ℕ} (hi : i < k) (f : ι → ℝ) (g : (ι → ℝ) → ℝ) :
    P.toPrefix.expect (i+1) (fun a => g (P.toPrefix.nextProb a) * (a.map f).sum) =
    ((i:ℝ)+1) * P.toPrefix.expect i (fun a => ∑ x ∈ s, P.toPrefix.nextProb a x *
      (g (P.toPrefix.nextProb (x::a)) * f x)) := by
  let L := P.toPrefix
  let w := fun a => L.mass a * g (L.nextProb a)
  have hh : ∀ a b, List.Perm a b → w a = w b := by
    intro a b he
    have hn : L.nextProb a = L.nextProb b := funext (P.perm_next he)
    unfold w
    rw [hn,show L.mass a = L.mass b from P.perm_mass he]
  unfold PrefixLaw.expect
  simp only [← mul_assoc]
  rw [sum_exchange s f i w hh]
  congr 1
  apply sum_congr rfl
  intro a ha
  rw [mul_sum]
  apply sum_congr rfl
  intro x hx
  dsimp only [w,L]
  rw [← mul_assoc,← mul_assoc,P.toPrefix.mass_next hi ha hx]

end SymmetricLaw
end
end RandomGrid.Tagged
