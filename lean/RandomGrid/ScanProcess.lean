import RandomGrid.RiskBound
import RandomGrid.Mixed
import RandomGrid.Surprisal

/-! The Section 3 scanner. Lines are indexed by a direction and any
point on the line. Repeated copies have identical counters. Trial
probabilities are zero on skipped sites. -/
namespace RandomGrid.Scan
open Finset Real
noncomputable section
open scoped Classical
variable {n : ℕ}

structure Params (n : ℕ) where
  u : Point n → ℝ
  β : ℝ
  τ : ℝ
  ρ : ℝ
  T : ℝ
  E : ℕ
  nonneg : ∀ i, 0 ≤ u i
  threshold : 1 < T
  trial_cap : ∀ i, u i*T ≤ β
  beta : β ∈ Set.Icc (0:ℝ) (1/2)
  tau : 0 ≤ τ
  rho : β ≤ ρ
  load : ∀ d x, lineLoad u d x + τ ≤ 1/2

structure State (n : ℕ) where
  past : Finset (Point n)
  wins : Finset (Point n)
  Z : Point n → ℝ
  F : Dir n → Point n → ℝ
  S : Dir n → Point n → ℝ
  P : Dir n → Point n → ℝ
  Q : Point n → Point n → ℝ
  trial : Point n → ℝ
  reduced : Point n → Dir n → ℝ
  score : ℝ

def initial (n : ℕ) : State n :=
  ⟨∅,∅,fun _ => 1,fun _ _ => 1,fun _ _ => 0,fun _ _ => 0,
    fun _ _ => 0,fun _ => 0,fun _ _ => 0,0⟩

def occupied (s : State n) (d : Dir n) (i : Point n) : Prop :=
  ∃ j ∈ s.wins, key d j = key d i

def off (x y i : Point n) : Prop := det x y i ≠ 0

namespace Params
variable (c : Params n)

def limit (d : Dir n) (x : Point n) := 2*(lineLoad c.u d x + c.τ + c.β)

def safe (s : State n) : Prop :=
  (∀ d x, s.S d x ≤ lineLoad c.u d x + c.τ) ∧ (∀ x y, s.Q x y ≤ c.ρ)

def live (s : State n) (x : Point n) : Prop :=
  x ∉ s.past ∧ c.safe s ∧ 0 < c.u x ∧ 0 < s.Z x ∧ s.Z x < c.T

def probability (i : Point n) (s : State n) :=
  if c.live s i then c.u i*s.Z i else 0

def marked (s : State n) (x i : Point n) : Prop :=
  ht (joinDir x i) ≤ c.E ∨
  ∃ j ∈ s.wins, j ≠ x ∧ key (joinDir x i) j = key (joinDir x i) i

def exposed (s : State n) (x y i : Point n) : Prop :=
  off x y i ∧ c.marked s x i ∧ c.marked s y i

def changes (s : State n) (i x : Point n) : Prop :=
  x ≠ i ∧ c.live s x ∧ occupied s (joinDir x i) i

def next (i : Point n) (s : State n) (b : Bool) : State n :=
  let p := c.probability i s
  { past := insert i s.past
    wins := if b then insert i s.wins else s.wins
    Z := fun x => if c.changes s i x then s.Z x * update p b else s.Z x
    F := fun d x => if key d i = key d x ∧ occupied s d i then s.F d x * update p b else s.F d x
    S := fun d x => s.S d x + if key d i = key d x then p/s.F d i else 0
    P := fun d x => s.P d x + if key d i = key d x then p else 0
    Q := fun x y => s.Q x y + if c.exposed s x y i then p else 0
    trial := fun x => if x = i then p else s.trial x
    reduced := fun x d => if x = i then p/s.F d i else s.reduced x d
    score := if b then s.score - log p else s.score }

theorem probability_cap (i : Point n) (s : State n) :
    c.probability i s ∈ Set.Icc 0 c.β := by
  rw [probability]
  split
  next h =>
    exact ⟨mul_nonneg (c.nonneg i) h.2.2.2.1.le,
      (mul_le_mul_of_nonneg_left h.2.2.2.2.le (c.nonneg i)).trans (c.trial_cap i)⟩
  next => exact ⟨le_rfl,c.beta.1⟩

theorem probability_small (i : Point n) (s : State n) :
    c.probability i s ∈ Set.Icc (0:ℝ) (1/2) :=
  ⟨(c.probability_cap i s).1,(c.probability_cap i s).2.trans c.beta.2⟩

theorem probability_pos (i : Point n) (s : State n) :
    0 < c.probability i s ↔ c.live s i := by
  rw [probability]
  split
  next h => exact iff_of_true (mul_pos h.2.2.1 h.2.2.2.1) h
  next h => simp [h]

def process : Process (Point n) (State n) where
  prob := c.probability
  valid i s := ⟨(c.probability_small i s).1,(c.probability_small i s).2.trans (by norm_num)⟩
  next := c.next

theorem safe_initial : c.safe (initial n) := by
  constructor
  · exact fun d x => add_nonneg (load_nn c.nonneg d x) c.tau
  · exact fun _ _ => c.beta.1.trans c.rho

end Params
end
end RandomGrid.Scan
