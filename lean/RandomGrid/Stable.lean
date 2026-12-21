import RandomGrid.Process

/-! Induction on the reachable states of an adaptive finite experiment. -/
namespace RandomGrid.Scan.Process
open Finset
noncomputable section

variable {ι σ : Type*}

structure Stable (P : Process ι σ) (I : List ι → σ → Prop) : Prop where
  fail : ∀ i l s, I (i::l) s → P.prob i s < 1 → I l (P.next i s false)
  pass : ∀ i l s, I (i::l) s → 0 < P.prob i s → I l (P.next i s true)

variable {P : Process ι σ} {I : List ι → σ → Prop} {l : List ι} {s t : σ}

theorem Stable.terminal (h : P.Stable I) (hs : I l s) (ht : P.Reach l s t) : I [] t := by
  induction l generalizing s with
  | nil =>
    change t = s at ht
    exact ht.symm ▸ hs
  | cons i l ih =>
    rcases ht with ⟨hf,ht⟩|⟨hp,ht⟩
    · exact ih (h.fail i l s hs hf) ht
    · exact ih (h.pass i l s hs hp) ht

theorem Stable.upper (h : P.Stable I) {F : σ → ℝ} (V : List ι → σ → ℝ)
    (hs : I l s)
    (local_le : ∀ i l s, I (i::l) s → P.step i s (V l) ≤ V (i::l) s)
    (terminal_le : ∀ t, I [] t → F t ≤ V [] t) :
    P.run l s F ≤ V l s :=
  le_trans (run_mono fun t ht => terminal_le t (h.terminal hs ht))
    (supermartingale I V hs h.fail h.pass local_le)

theorem Stable.martingale (h : P.Stable I) (V : List ι → σ → ℝ) (hs : I l s)
    (local_eq : ∀ i l s, I (i::l) s → P.step i s (V l) = V (i::l) s) :
    P.run l s (V []) = V l s := by
  have a := supermartingale I V hs h.fail h.pass (fun i l s hu => (local_eq i l s hu).le)
  have b := supermartingale I (fun l t => (-1)*V l t) hs h.fail h.pass (by
    intro i l t ht
    have he := local_eq i l t ht
    unfold step at he ⊢
    dsimp only
    linarith)
  dsimp only at b
  rw [run_mul] at b
  linarith

end
end RandomGrid.Scan.Process
