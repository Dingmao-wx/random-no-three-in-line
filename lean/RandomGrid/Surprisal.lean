import RandomGrid.ProcessLaw

/-! An output that distinguishes the branches retains at least the
information accumulated at successful trials. Only reachable branches
are charged, so logarithms of zero are never used. -/
namespace RandomGrid.Scan.Process
open Finset Real
noncomputable section

variable {ι σ α : Type*} [DecidableEq α] (P : Process ι σ)
    (out : σ → α) (score : σ → ℝ)

def Coding : List ι → σ → Prop
  | [], _ => True
  | i :: l, s =>
    (P.prob i s < 1 → score (P.next i s false) ≤ score s ∧ Coding l (P.next i s false)) ∧
    (0 < P.prob i s → score (P.next i s true) ≤ score s-log (P.prob i s) ∧
      Coding l (P.next i s true)) ∧
    (P.prob i s < 1 → 0 < P.prob i s → ∀ u v,
      P.Reach l (P.next i s false) u → P.Reach l (P.next i s true) v → out u ≠ out v)

theorem atom_cons (i : ι) (l : List ι) (s : σ) (a : α) :
    P.atom (i::l) s out a = (1-P.prob i s)*P.atom l (P.next i s false) out a +
      P.prob i s*P.atom l (P.next i s true) out a := rfl

variable {P out score} {l : List ι} {s t : σ}

theorem atom_score (h : P.Coding out score l s) (ht : P.Reach l s t) :
    0 < P.atom l s out (out t) ∧ P.atom l s out (out t) ≤ exp (score s-score t) := by
  induction l generalizing s with
  | nil =>
    change t = s at ht
    subst t
    simp [atom,run]
  | cons i l ih =>
    rw [Coding] at h
    rw [atom_cons]
    obtain ⟨hp,hq⟩ := P.valid i s
    rcases ht with ⟨hf,hu⟩|⟨hf,hu⟩
    · have he : P.prob i s * P.atom l (P.next i s true) out (out t) = 0 := by
        rcases hp.eq_or_lt with he|he
        · rw [← he,zero_mul]
        rw [atom_zero _ _ _ _ (fun v hv => (h.2.2 hf he t v hu hv).symm),mul_zero]
      rw [he,add_zero]
      obtain ⟨hs,hc⟩ := h.1 hf
      obtain ⟨ha,hb⟩ := ih hc hu
      exact ⟨mul_pos (sub_pos.mpr hf) ha,
        (mul_le_of_le_one_left ha.le (by linarith)).trans
          (hb.trans (exp_le_exp.mpr (sub_le_sub_right hs _)))⟩
    · have he : (1-P.prob i s) * P.atom l (P.next i s false) out (out t) = 0 := by
        rcases hq.eq_or_lt with he|he
        · rw [he,sub_self,zero_mul]
        rw [atom_zero _ _ _ _ (fun v hv => h.2.2 he hf v t hv hu),mul_zero]
      rw [he,zero_add]
      obtain ⟨hs,hc⟩ := h.2.1 hf
      obtain ⟨ha,hb⟩ := ih hc hu
      refine ⟨mul_pos hf ha,(mul_le_mul_of_nonneg_left hb hp).trans ?_⟩
      conv_lhs => lhs; rw [← exp_log hf]
      rw [← exp_add,exp_le_exp]
      linarith

theorem information {n : ℕ} {S : Finset (Point n)} {result : σ → Finset (Point n)}
    (hs : ∀ t, P.Reach l s t → result t ∈ outputs S)
    (hc : P.Coding result score l s) (h₀ : score s = 0) :
    P.run l s score ≤ (P.law l s result hs).entropy := by
  rw [law_entropy]
  apply run_mono
  intro t ht
  obtain ⟨hp,hq⟩ := atom_score hc ht
  have he := log_le_log hp hq
  rw [log_exp,h₀] at he
  linarith

end
end RandomGrid.Scan.Process
