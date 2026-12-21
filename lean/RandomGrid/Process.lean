import RandomGrid.SizeEntropy

/-! A finite adaptive Bernoulli process. Only positive-probability
transitions impose conditions on reachable states. -/
namespace RandomGrid.Scan
open Finset
noncomputable section

structure Process (ι σ : Type*) where
  prob : ι → σ → ℝ
  valid : ∀ i s, prob i s ∈ Set.Icc (0:ℝ) 1
  next : ι → σ → Bool → σ

namespace Process
variable {ι σ : Type*} (P : Process ι σ)

def step (i : ι) (s : σ) (F : σ → ℝ) :=
  (1-P.prob i s)*F (P.next i s false) + P.prob i s*F (P.next i s true)

def run : List ι → σ → (σ → ℝ) → ℝ
  | [], s, F => F s
  | i :: l, s, F => P.step i s (fun t => run l t F)

def Reach : List ι → σ → σ → Prop
  | [], s, t => t = s
  | i :: l, s, t =>
    (P.prob i s < 1 ∧ Reach l (P.next i s false) t) ∨
    (0 < P.prob i s ∧ Reach l (P.next i s true) t)

variable {P} {l : List ι} {s : σ} {F G : σ → ℝ}

theorem step_mono {i : ι}
    (hf : P.prob i s < 1 → F (P.next i s false) ≤ G (P.next i s false))
    (ht : 0 < P.prob i s → F (P.next i s true) ≤ G (P.next i s true)) :
    P.step i s F ≤ P.step i s G := by
  obtain ⟨ha,hb⟩ := P.valid i s
  unfold step
  apply add_le_add
  · rcases hb.eq_or_lt with he|he
    · rw [he,sub_self,zero_mul,zero_mul]
    · exact mul_le_mul_of_nonneg_left (hf he) (sub_nonneg.mpr hb)
  · rcases ha.eq_or_lt with he|he
    · rw [← he,zero_mul,zero_mul]
    · exact mul_le_mul_of_nonneg_left (ht he) ha

theorem run_mono (h : ∀ t, P.Reach l s t → F t ≤ G t) :
    P.run l s F ≤ P.run l s G := by
  induction l generalizing s with
  | nil => exact h s rfl
  | cons i l ih =>
    rw [run,run]
    apply step_mono
    · exact fun hf => ih fun t ht => h t (Or.inl ⟨hf,ht⟩)
    · exact fun hu => ih fun t ht => h t (Or.inr ⟨hu,ht⟩)

theorem run_congr (h : ∀ t, P.Reach l s t → F t = G t) :
    P.run l s F = P.run l s G :=
  le_antisymm (run_mono fun t ht => (h t ht).le) (run_mono fun t ht => (h t ht).ge)

variable (P l s F G)

@[simp] theorem run_const (c : ℝ) : P.run l s (fun _ => c) = c := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih =>
    simp only [run,step,ih]
    ring

theorem run_add :
    P.run l s (fun t => F t+G t) = P.run l s F + P.run l s G := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih =>
    simp only [run,step,ih]
    ring

theorem run_mul (a : ℝ) :
    P.run l s (fun t => a*F t) = a*P.run l s F := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih =>
    simp only [run,step,ih]
    ring

theorem run_sub :
    P.run l s (fun t => F t-G t) = P.run l s F - P.run l s G := by
  have he : (fun t => F t-G t) = fun t => F t+(-1)*G t := by funext t; ring
  rw [he,run_add,run_mul]
  ring

theorem run_sum {α : Type*} (A : Finset α) (f : α → σ → ℝ) :
    P.run l s (fun t => ∑ i ∈ A, f i t) = ∑ i ∈ A, P.run l s (f i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih => simp only [sum_insert ha,run_add,ih]

variable {P l s F}

theorem run_nonneg (h : ∀ t, P.Reach l s t → 0 ≤ F t) : 0 ≤ P.run l s F := by
  simpa only [run_const] using run_mono (P := P) (l := l) (s := s) (F := fun _ => 0) (G := F) h

theorem supermartingale (I : List ι → σ → Prop) (V : List ι → σ → ℝ)
    (initial : I l s)
    (fail : ∀ i l s, I (i::l) s → P.prob i s < 1 → I l (P.next i s false))
    (pass : ∀ i l s, I (i::l) s → 0 < P.prob i s → I l (P.next i s true))
    (local_le : ∀ i l s, I (i::l) s → P.step i s (V l) ≤ V (i::l) s) :
    P.run l s (V []) ≤ V l s := by
  induction l generalizing s with
  | nil => exact le_rfl
  | cons i l ih =>
    rw [run]
    exact le_trans (step_mono (fun h => ih (fail i l s initial h))
      (fun h => ih (pass i l s initial h))) (local_le i l s initial)

end Process
end
end RandomGrid.Scan
