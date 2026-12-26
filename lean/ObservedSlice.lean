import TerminalMass
import BridgeInputs

/-! Observed uniform laws and the exact free-insertion identity with one fewer point. -/
namespace Conditioning.Bridges
open Finset Real Decouple Stein Slices
noncomputable section
variable {α : Type*} [DecidableEq α] [Fintype α] {p : ℝ}
variable {m : ℕ} {ι X : Type*} {A : Action ι X} {i z : ι}
variable (obs : Finset α → X)

def law (m : ℕ) : (X → ℝ) →ₗ[ℝ] ℝ where
  toFun f := slice univ m (fun s => f (obs s))
  map_add' f g := level_add m (fun s => f (obs s)) (fun s => g (obs s))
  map_smul' a f := by
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul]
    exact level_scale m a (fun s => f (obs s))

omit [DecidableEq α] in
theorem law_normal (hm : m ≤ Fintype.card α) : Normal (law obs m) := by
  intro f H hf
  refine (level_abs m (fun s => f (obs s))).trans ?_
  exact (level_mono (m := m) (fun s _ => hf (obs s))).trans_eq
    (slice_const univ (by simpa using hm) H)

variable (w : Score α)
def ExactStep (step : X → X) :=
  ∀ (s : Finset α) (x : α), x ∉ s → w.val x (insert x s) ≠ 0 →
    obs (insert x s) = step (obs s)

theorem free_identity {step : X → X} (hm : m < Fintype.card α)
    (hs : ExactStep obs w step) (f : X → ℝ) :
    slice univ (m+1) (fun s => w.incoming s * f (obs s)) =
      slice univ m (fun s => vacant w m s * f (step (obs s))) := by
  have hh := insert_identity w univ (show m < (univ : Finset α).card by simpa)
    (fun s => f (obs s))
  rw [hh,card_univ,← level_scale]
  unfold slice
  congr 1
  apply sum_congr rfl
  intro s _
  simp only [vacant,rate,mul_assoc,sum_mul]
  congr 1
  apply sum_congr rfl
  intro x hx
  by_cases he : w.val x (insert x s) = 0
  · rw [he,zero_mul,zero_mul]
  rw [hs s x (mem_sdiff.mp hx).2 he]

variable (u : Coordinate A i)
def Counts := ∀ s, (u.N (obs s):ℝ) = w.incoming s

omit [Fintype α] [DecidableEq α] in
theorem count_eval (hc : Counts obs w u) (f : X → ℝ) (s : Finset α) :
    times u.N f (obs s) = w.incoming s * f (obs s) := by
  rw [times,hc]

theorem free_input (h : Central α p m) (hm : m < Fintype.card α)
    (hc : Counts obs w u) (hs : ExactStep obs w (fun x => A.go i 1 (A.go z 1 x)))
    {d : ℝ} (hd : sourceCost w m p ≤ w.total p * d) :
    Free u (law obs m) (law obs (m+1)) z (w.total p) d := by
  intro f H hh hf
  let g := fun s => f (A.go i 1 (A.go z 1 (obs s)))
  change |w.total p * slice univ m g -
    slice univ (m+1) (fun s => times u.N f (obs s))| ≤ _
  simp_rw [count_eval obs w u hc]
  rw [free_identity obs w hm hs,abs_sub_comm]
  refine (level_test m (vacant w m) (w.total p) (g := g) (fun _ => hf _)).trans ?_
  exact (mul_le_mul_of_nonneg_left ((source_error w h).trans hd) hh).trans_eq (by ring)

theorem centered_input (h : Central α p m) (h' : Central α p (m+1))
    (hc : Counts obs w u) {e : ℝ} (he : targetCost w m p ≤ w.total p * e) :
    Centered u (law obs (m+1)) (w.total p) e := by
  intro f H hh hf
  change |slice univ (m+1) (fun s => times u.N f (obs s)) -
    w.total p * slice univ (m+1) (fun s => f (obs s))| ≤ _
  simp_rw [count_eval obs w u hc]
  refine (level_test (m+1) w.incoming (w.total p) (g := fun s => f (obs s))
    (fun _ => hf _)).trans ?_
  exact (mul_le_mul_of_nonneg_left ((target_error w h h').trans he) hh).trans_eq (by ring)

end
end Conditioning.Bridges
