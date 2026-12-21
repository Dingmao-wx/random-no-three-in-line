import RandomGrid.Process
import RandomGrid.ScanVariance

/-! The law of a finite-valued output and its expectation identities. -/
namespace RandomGrid.Scan.Process
open Finset Real Tagged
noncomputable section

variable {ι σ α : Type*} [DecidableEq α] (P : Process ι σ)
    (l : List ι) (s : σ) (out : σ → α)

def atom (a : α) := P.run l s (fun t => if out t = a then 1 else 0)

theorem atom_nn (a : α) : 0 ≤ P.atom l s out a := by
  apply run_nonneg
  intro t _
  split <;> norm_num

theorem atom_zero {a : α} (h : ∀ t, P.Reach l s t → out t ≠ a) :
    P.atom l s out a = 0 := by
  unfold atom
  exact (run_congr (G := fun _ => 0) (fun t ht => if_neg (h t ht))).trans (P.run_const l s 0)

theorem average {A : Finset α} (ha : ∀ t, P.Reach l s t → out t ∈ A)
    (g : α → ℝ) :
    (∑ a ∈ A, P.atom l s out a*g a) = P.run l s (fun t => g (out t)) := by
  let f := fun a t => g a*(if out t = a then (1:ℝ) else 0)
  have he (a : α) : P.atom l s out a*g a = P.run l s (f a) := by
    unfold atom f
    rw [run_mul,mul_comm]
  simp_rw [he]
  rw [← run_sum]
  apply run_congr
  intro t ht
  simp [f,mul_ite,ha t ht]

theorem atom_total {A : Finset α} (ha : ∀ t, P.Reach l s t → out t ∈ A) :
    ∑ a ∈ A, P.atom l s out a = 1 := by
  simpa only [mul_one,run_const] using P.average l s out ha (fun _ => 1)

variable {n : ℕ} {S : Finset (Point n)} (result : σ → Finset (Point n))
    (hs : ∀ t, P.Reach l s t → result t ∈ outputs S)

def law (hs : ∀ t, P.Reach l s t → result t ∈ outputs S) : Law S where
  p := P.atom l s result
  nn X _ := P.atom_nn l s result X
  total := P.atom_total l s result hs

theorem law_mean :
    (P.law l s result hs).mean = P.run l s (fun t => ((result t).card:ℝ)) :=
  P.average l s result hs (fun X => X.card)

theorem law_second :
    (P.law l s result hs).second = P.run l s (fun t => ((result t).card:ℝ)^2) :=
  P.average l s result hs (fun X => (X.card:ℝ)^2)

theorem law_entropy :
    (P.law l s result hs).entropy =
      P.run l s (fun t => -log (P.atom l s result (result t))) := by
  rw [← P.average l s result hs (fun X => -log (P.atom l s result X))]
  simp only [Law.entropy,entropyTerm,law,mul_neg]

end
end RandomGrid.Scan.Process
