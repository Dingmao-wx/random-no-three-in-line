import ProductShift

/-! Relabel the residue by a permutation chosen from the observed counts.
There is no smoothness requirement on this choice. -/
namespace Conditioning.Bridges
open Filter Topology Finset Real Decouple Stein Slices
noncomputable section
open scoped Classical
variable {α : Type*} [DecidableEq α] [Fintype α] {m B k S : ℕ}
variable {p a b c δ A : ℝ}
variable {H : Finset (Finset α)} {r : Finset α → ℕ} {w : Score α}
variable {U : List (Finset α)} {F : Finset α} {f : ℕ → List ℕ → ℝ}

variable {q : ℕ}

theorem product_sum_eq (H : Finset (Finset α)) (U : List (Finset α))
    (hp : 0 ≤ p) (hu : p ≤ 1) {g : ℕ → List ℕ → ℝ}
    (hf : ∀ i t, |f i t| ≤ 1) (hg : ∀ i t, |g i t| ≤ 1)
    (he : ∀ t, ∑ i ∈ range q, f i t = ∑ i ∈ range q, g i t) :
    ∑ i ∈ range q, hProduct H p U (f i) = ∑ i ∈ range q, hProduct H p U (g i) := by
  induction U generalizing f g with
  | nil => exact he []
  | cons F U ih =>
    have hm : 0 ≤ hMean H F p := total_pos _ hp hu
    let av := fun (G : ℕ → List ℕ → ℝ) i t =>
      Stein.mean (hMean H F p) (fun j => G i (j::t))
    refine ih (f := av f) (g := av g)
      (fun _ _ => Square.mean_unit hm (fun _ => hf _ _))
      (fun _ _ => Square.mean_unit hm (fun _ => hg _ _)) ?_
    intro t
    have ha := hasSum_sum (s := range q)
      (fun i _ => unit_series hm (g := fun j => f i (j::t)) (fun _ => hf _ _))
    have hb := hasSum_sum (s := range q)
      (fun i _ => unit_series hm (g := fun j => g i (j::t)) (fun _ => hg _ _))
    simp only [← mul_sum,he] at ha hb
    exact ha.unique hb

def ResiduePerm (q : ℕ) (perm : List ℕ → ℕ → ℕ) :=
  ∀ t, Set.BijOn (perm t) (↑(range q) : Set ℕ) (↑(range q) : Set ℕ)

def UniformMod (H : Finset (Finset α)) (r : Finset α → ℕ) (p : ℝ)
    (m q : ℕ) (U : List (Finset α)) (E : ℝ) :=
  ∀ f : ℕ → List ℕ → ℝ, (∀ i t, |f i t| ≤ 1) → residueError H r p m q U f ≤ E

variable {E : ℝ} {perm : List ℕ → ℕ → ℕ}

theorem residue_relabel (hp : 0 ≤ p) (hu : p ≤ 1) (h : UniformMod H r p m q U E)
    (hperm : ResiduePerm q perm) (hf : ∀ i t, |f i t| ≤ 1) :
    |slice univ m (fun s => f (perm (hCounts H U s) (r s%q)) (hCounts H U s)) -
      (∑ j ∈ range q, hProduct H p U (f j))/q| ≤ E := by
  let g := fun i t => f (perm t i) t
  have hg : ∀ i t, |g i t| ≤ 1 := fun _ _ => hf _ _
  have he (t) : ∑ i ∈ range q, g i t = ∑ i ∈ range q, f i t := by
    exact sum_bij (fun i _ => perm t i) (fun _ hi => (hperm t).mapsTo hi)
      (fun _ hi _ hj he => (hperm t).injOn hi hj he)
      (fun _ hj => by obtain ⟨i,hi,hv⟩ := (hperm t).surjOn hj; exact ⟨i,hi,hv⟩)
      (fun _ _ => rfl)
  rw [← product_sum_eq H U hp hu hg hf he]
  exact h g hg

theorem residue_add (hp : 0 ≤ p) (hu : p ≤ 1) (h : UniformMod H r p m q U E)
    (d : List ℕ → ℕ) : UniformMod H (fun s => d (hCounts H U s) + r s) p m q U E := by
  intro f hf
  let g := fun i t => f ((d t+i)%q) t
  have hg : ∀ i t, |g i t| ≤ 1 := fun _ _ => hf _ _
  have he (t) : ∑ i ∈ range q, g i t = ∑ i ∈ range q, f i t :=
    periodic_sum q (d t) (fun i => f i t)
  have hh := h g hg
  rw [residueError,product_sum_eq H U hp hu hg hf he] at hh
  simpa only [residueError,g,Nat.add_mod_mod] using hh

end
end Conditioning.Bridges
