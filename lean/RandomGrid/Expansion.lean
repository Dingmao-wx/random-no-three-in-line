import RandomGrid.Overlap
import RandomGrid.Fractional

/-! The finite expansion in §4. Only joint containment upper bounds are used. -/
namespace RandomGrid
open Finset
noncomputable section

theorem swap_filtered {α β : Type*} (S : Finset α) (T : Finset β) (p : α → β → Prop)
    [∀ a b, Decidable (p a b)] (f : α → β → ℝ) :
    (∑ a ∈ S, ∑ b ∈ T.filter (p a), f a b) =
    ∑ b ∈ T, ∑ a ∈ S.filter (fun a => p a b), f a b := by
  simp only [sum_filter]
  exact sum_comm

variable {V : Type*} [DecidableEq V]
def inside (F : Finset (Finset V)) (R : Finset V) := F.filter (fun X => X ⊆ R)
def covers (D : Finset (Finset V)) (X : Finset V) := D.filter (fun R => X ⊆ R)

theorem inside_grid {n k : ℕ} (R : Finset (Point n)) :
    inside (layer univ k) R = layer R k := by
  ext X
  simp only [inside, mem_filter, mem_layer, subset_univ, true_and]
  tauto

theorem neighbour_inside (F : Finset (Finset V)) (R X : Finset V) (A : ℕ → Prop) :
    neighbours (inside F R) A X = inside (neighbours F A X) R := by
  ext Y
  simp only [mem_neighbours, inside, mem_filter]
  tauto

theorem inside_first_moment (D F : Finset (Finset V)) (w : Finset V → ℝ) :
    (∑ R ∈ D, w R * ((inside F R).card : ℝ)) =
      ∑ Y ∈ F, ∑ R ∈ covers D Y, w R := by
  simpa only [inside, covers, sum_const, nsmul_eq_mul, mul_comm] using
    swap_filtered D F (fun R Y => Y ⊆ R) (fun R _ => w R)

theorem covers_covers (D : Finset (Finset V)) (X Y : Finset V) :
    covers (covers D X) Y = covers D (X ∪ Y) := by
  ext R
  simp only [covers, mem_filter, union_subset_iff, and_assoc]

def pieces (X : Finset V) (A : ℕ → Prop) :=
  by classical exact X.powerset.filter fun C => A C.card

omit [DecidableEq V] in
@[simp] theorem mem_pieces {X C : Finset V} {A : ℕ → Prop} :
    C ∈ pieces X A ↔ C ⊆ X ∧ A C.card := by
  classical
  simp [pieces]

/-- A collection of masks with weights w. The only property needed is the
upper bound on the mass of masks containing any prescribed T. -/
def Containment (D : Finset (Finset V)) (w : Finset V → ℝ) (p : ℝ) : Prop :=
  ∀ T : Finset V, (∑ R ∈ covers D T, w R) ≤ p ^ T.card

lemma neighbour_mass {D F : Finset (Finset V)} {w : Finset V → ℝ}
    {p : ℝ} (hp : 0 ≤ p) (hD : Containment D w p) {k : ℕ}
    (hF : ∀ Y ∈ F, Y.card = k) (X : Finset V) (hx : X ∈ F) (A : ℕ → Prop) :
    (∑ R ∈ covers D X, w R * ((neighbours (inside F R) A X).card : ℝ)) ≤
      p ^ k * ∑ C ∈ pieces X A, p ^ (k - C.card) * ((covers F C).card : ℝ) := by
  classical
  simp_rw [neighbour_inside]
  rw [inside_first_moment]
  have hm : ∀ Y ∈ neighbours F A X, X ∩ Y ∈ pieces X A := by
    intro Y hy
    exact mem_pieces.mpr ⟨inter_subset_left, (mem_neighbours.mp hy).2⟩
  rw [← sum_fiberwise_of_maps_to (g := fun Y => X ∩ Y) hm, mul_sum]
  apply sum_le_sum
  intro C hc
  let G := (neighbours F A X).filter fun Y => X ∩ Y = C
  have sub : G ⊆ covers F C := by
    intro Y hy
    obtain ⟨hY, he⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨(mem_neighbours.mp hY).1, he ▸ inter_subset_right⟩
  have ht (Y : Finset V) (hy : Y ∈ G) :
      (∑ R ∈ covers (covers D X) Y, w R) ≤ p ^ k * p ^ (k - C.card) := by
    have he : X ∩ Y = C := (mem_filter.mp hy).2
    have hj := card_union_add_card_inter X Y
    rw [he, hF X hx, hF Y (mem_filter.mp (sub hy)).1] at hj
    have hb := card_le_card (mem_pieces.mp hc).1
    rw [hF X hx] at hb
    rw [covers_covers, ← pow_add, ← show (X ∪ Y).card = k + (k - C.card) by omega]
    exact hD _
  calc
    _ ≤ G.card • (p ^ k * p ^ (k - C.card)) := sum_le_card_nsmul G _ _ ht
    _ = p ^ k * (p ^ (k - C.card) * (G.card : ℝ)) := by rw [nsmul_eq_mul]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hp _)
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hp _)
      exact_mod_cast card_le_card sub

theorem restricted_expansion {D F : Finset (Finset V)} {w : Finset V → ℝ}
    {p θ : ℝ} (hp : 0 ≤ p) (hw : ∀ R ∈ D, 0 ≤ w R) (hD : Containment D w p)
    {k : ℕ} (hF : ∀ Y ∈ F, Y.card = k) (A : ℕ → Prop)
    (ht : 0 < θ) (hu : θ ≤ 1) :
    (∑ R ∈ D, w R * U (inside F R) A θ) ≤
      ∑ X ∈ F, p ^ k * ∑ C ∈ pieces X A,
        (p ^ (k - C.card) * ((covers F C).card : ℝ)) ^ θ := by
  unfold U inside
  simp only [mul_sum]
  rw [swap_filtered D F (fun R X => X ⊆ R)]
  apply sum_le_sum
  intro X hx
  let f := fun C : Finset V => p ^ (k - C.card) * ((covers F C).card : ℝ)
  have hf (C : Finset V) (_ : C ∈ pieces X A) : 0 ≤ f C :=
    mul_nonneg (pow_nonneg hp _) (Nat.cast_nonneg _)
  have hs : (∑ R ∈ covers D X, w R) ≤ p ^ k := by rw [← hF X hx]; exact hD X
  rw [← mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (fractional_sum (pieces X A) f hf ht hu) (pow_nonneg hp k))
  exact conditional_fractional (covers D X) w
    (fun R => ((neighbours (inside F R) A X).card : ℝ))
    (fun R hr => hw R (mem_filter.mp hr).1) (fun _ _ => Nat.cast_nonneg _)
    (pow_nonneg hp _) (sum_nonneg hf) hs (neighbour_mass hp hD hF X hx A) ht hu

end
end RandomGrid
