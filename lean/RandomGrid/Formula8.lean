import RandomGrid.Models

/-! Formula (8), with the intersection size retained. -/
namespace RandomGrid
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V]

def overlapSum (S : Finset V) (F : Finset (Finset V)) (r : ℕ) (q : ℝ) :=
  ∑ C ∈ S.powersetCard r, ((covers F C).card : ℝ) ^ q

def ranks (k : ℕ) (A : ℕ → Prop) :=
  by classical exact (range (k+1)).filter A

@[simp] theorem mem_ranks {k r : ℕ} {A : ℕ → Prop} :
    r ∈ ranks k A ↔ r ≤ k ∧ A r := by
  classical
  simp [ranks, Nat.lt_succ_iff]

lemma reorganize {F : Finset (Finset V)} {S : Finset V} {k : ℕ}
    (hs : ∀ X ∈ F, X ⊆ S) (hk : ∀ X ∈ F, X.card = k)
    (A : ℕ → Prop) (f : Finset V → ℝ) :
    (∑ X ∈ F, ∑ C ∈ pieces X A, f C) =
    ∑ r ∈ ranks k A, ∑ C ∈ S.powersetCard r, ((covers F C).card : ℝ) * f C := by
  classical
  let T := S.powerset.filter (fun C => C.card ∈ ranks k A)
  have ht (X : Finset V) (hx : X ∈ F) :
      pieces X A = T.filter (fun C => C ⊆ X) := by
    ext C
    simp only [mem_pieces, T, mem_filter, mem_powerset, mem_ranks]
    constructor
    · rintro ⟨hc, ha⟩
      exact ⟨⟨hc.trans (hs X hx), (card_le_card hc).trans_eq (hk X hx), ha⟩, hc⟩
    · rintro ⟨⟨_, _, ha⟩, hc⟩
      exact ⟨hc, ha⟩
  have hr (r : ℕ) (h : r ∈ ranks k A) :
      T.filter (fun C => C.card = r) = S.powersetCard r := by
    ext C
    simp only [T, mem_filter, mem_powerset, mem_powersetCard]
    exact ⟨fun hh => ⟨hh.1.1, hh.2⟩, fun hh => ⟨⟨hh.1, hh.2.symm ▸ h⟩, hh.2⟩⟩
  calc
    _ = ∑ X ∈ F, ∑ C ∈ T.filter (fun C => C ⊆ X), f C :=
      sum_congr rfl fun X hx => by rw [ht X hx]
    _ = ∑ C ∈ T, ((covers F C).card : ℝ) * f C := by
      simpa only [sum_const, nsmul_eq_mul, covers] using
        swap_filtered F T (fun X C => C ⊆ X) (fun _ C => f C)
    _ = _ := by
      have hm : ∀ C ∈ T, C.card ∈ ranks k A := fun _ h => (mem_filter.mp h).2
      rw [← sum_fiberwise_of_maps_to (g := Finset.card) hm]
      exact sum_congr rfl fun r h => by rw [hr r h]

theorem formula8 {D F : Finset (Finset V)} {S : Finset V} {w : Finset V → ℝ}
    {p θ : ℝ} (hp : 0 < p) (hw : ∀ R ∈ D, 0 ≤ w R) (hD : Containment D w p)
    {k : ℕ} (hs : ∀ X ∈ F, X ⊆ S) (hk : ∀ X ∈ F, X.card = k)
    (A : ℕ → Prop) (ht : 0 < θ) (hu : θ ≤ 1) :
    (∑ R ∈ D, w R * U (inside F R) A θ) ≤
      ∑ r ∈ ranks k A, p ^ ((1 + θ) * k - θ * r) * overlapSum S F r (1+θ) := by
  refine (restricted_expansion hp.le hw hD hk A ht hu).trans_eq ?_
  simp_rw [mul_sum]
  rw [reorganize hs hk A (fun C => p ^ k *
    (p ^ (k - C.card) * ((covers F C).card : ℝ)) ^ θ)]
  apply sum_congr rfl
  intro r hr
  unfold overlapSum
  rw [mul_sum]
  apply sum_congr rfl
  intro C hc
  have he : C.card = r := (mem_powersetCard.mp hc).2
  have hle := (mem_ranks.mp hr).1
  have he' : (1 + θ) * k - θ * r = (k : ℝ) + ((k-r : ℕ) : ℝ) * θ := by
    rw [Nat.cast_sub hle]
    ring
  rw [he, Real.mul_rpow (pow_nonneg hp.le _) (Nat.cast_nonneg _), he',
      Real.rpow_add hp, Real.rpow_natCast, Real.rpow_natCast_mul hp.le,
      Real.rpow_add_of_nonneg (Nat.cast_nonneg _) (by norm_num : (0:ℝ) ≤ 1) ht.le,
      Real.rpow_one]
  ring

variable {n k : ℕ}
def momentBound (n k : ℕ) (p θ : ℝ) (A : ℕ → Prop) :=
  ∑ r ∈ ranks k A, p ^ ((1 + θ) * k - θ * r) *
    overlapSum (univ : Finset (Point n)) (layer univ k) r (1+θ)

theorem grid_formula8 {D : Finset (Finset (Point n))} {w : Finset (Point n) → ℝ}
    {p θ : ℝ} (hp : 0 < p) (hw : ∀ R ∈ D, 0 ≤ w R) (hD : Containment D w p)
    (k : ℕ) (A : ℕ → Prop) (ht : 0 < θ) (hu : θ ≤ 1) :
    (∑ R ∈ D, w R * U (layer R k) A θ) ≤ momentBound n k p θ A := by
  simpa only [inside_grid, momentBound] using
    formula8 (F := layer (univ : Finset (Point n)) k) hp hw hD
      (fun X hx => (mem_layer.mp hx).1.1) (fun X hx => (mem_layer.mp hx).1.2) A ht hu

theorem bern_formula8 (n k : ℕ) {p θ : ℝ} (hp : 0 < p) (hu : p ≤ 1)
    (A : ℕ → Prop) (ht : 0 < θ) (ht' : θ ≤ 1) :
    (∑ R ∈ (univ : Finset (Point n)).powerset, bern univ p R * U (layer R k) A θ)
       ≤ momentBound n k p θ A :=
  grid_formula8 hp (fun R _ => bern_nonneg hp.le hu _ R) (bern_bound _ hp.le) k A ht ht'

theorem fixed_formula8 (n k b : ℕ) (hb : b ≤ (univ : Finset (Point n)).card)
    (hb' : 0 < b) {θ : ℝ} (A : ℕ → Prop) (ht : 0 < θ) (ht' : θ ≤ 1) :
    (∑ R ∈ (univ : Finset (Point n)).powersetCard b, fixed univ b R * U (layer R k) A θ)
       ≤ momentBound n k ((b : ℝ) / (univ : Finset (Point n)).card) θ A := by
  have hn := hb'.trans_le hb
  exact grid_formula8 (by positivity) (fun _ _ => by unfold fixed; positivity)
    (fixed_bound hb hn) k A ht ht'

end
end RandomGrid
