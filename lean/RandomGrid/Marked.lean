import RandomGrid.UniformOrder

/-! The actual probability space of ordered marked solutions in (9). -/
namespace RandomGrid.Tagged
open Finset Real
noncomputable section

variable {V : Type*} [DecidableEq V]

def label (C : Finset V) (x : V) := (x, decide (x ∈ C))
def isRed (x : V × Bool) := x.2 = true
instance (x : V × Bool) : Decidable (isRed x) := inferInstanceAs (Decidable (x.2 = true))

def marked (C X : Finset V) := X.image (label C)
def alphabet (D : Finset V) := D ×ˢ (univ : Finset Bool)
abbrev Pair (V : Type*) := Σ _ : Finset V, Finset V
def pairs (D : Finset V) (F : Finset (Finset V)) (r : ℕ) : Finset (Pair V) :=
  (D.powersetCard r).sigma (covers F)

theorem label_inj (C : Finset V) : Function.Injective (label C) :=
  fun _ _ he => congrArg Prod.fst he

theorem marked_size (C X : Finset V) : (marked C X).card = X.card :=
  card_image_of_injective X (label_inj C)

theorem recover (C X : Finset V) : (marked C X).image Prod.fst = X := by
  simp [marked,image_image,Function.comp_def,label]

theorem recover_red {C X : Finset V} (hc : C ⊆ X) :
    (marked C X).filter isRed = C.image (label C) := by
  rw [marked, filter_image]
  have he : X.filter (fun x => isRed (label C x)) = C := by
    ext x
    simp only [mem_filter,label,isRed,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨hc h,h⟩⟩
  rw [he]

theorem marked_injective {C X B Y : Finset V} (hc : C ⊆ X) (hb : B ⊆ Y)
    (he : marked C X = marked B Y) : C = B ∧ X = Y := by
  have hx : X = Y := by rw [← recover C X,he,recover]
  have hh := congrArg (fun T => T.filter isRed) he
  dsimp only at hh
  rw [recover_red hc,recover_red hb] at hh
  have hc' : marked C C = marked B B := hh
  exact ⟨by rw [← recover C C,hc',recover],hx⟩

variable {D : Finset V} {F : Finset (Finset V)} {k r : ℕ} {q : ℝ}

def markedData (hd : ∀ X ∈ F, X ⊆ D) (hk : ∀ X ∈ F, X.card = k)
    (hq : 1 < q) (hs : 0 < overlapSum D F r q) :
    OrderData (alphabet D) k (pairs D F r) where
  sets := fun a => marked a.1 a.2
  w := fun a => pairAtom D F r q a.1
  sub := by
    intro i hi z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨hd _ (mem_filter.mp (mem_sigma.mp hi).2).1 hx, mem_univ _⟩
  size := fun i hi => (marked_size _ _).trans (hk _ (mem_filter.mp (mem_sigma.mp hi).2).1)
  inj := by
    rintro ⟨C,X⟩ hi ⟨B,Y⟩ hj he
    obtain ⟨h₁,h₂⟩ := marked_injective (mem_filter.mp (mem_sigma.mp hi).2).2
      (mem_filter.mp (mem_sigma.mp hj).2).2 he
    dsimp only at h₁ h₂
    rw [h₁,h₂]
  nn := fun i _ => (pair_probability hq hs).1 i.1
  total := by
    rw [pairs,sum_sigma]
    exact (pair_probability hq hs).2

theorem ordered_pair_entropy (hd : ∀ X ∈ F, X ⊆ D) (hk : ∀ X ∈ F, X.card = k)
    (hq : 1 < q) (hs : 0 < overlapSum D F r q) :
    (markedData hd hk hq hs).ordered.toPrefix.entropy k =
      pairEntropy D F r q + log (k.factorial:ℝ) := by
  rw [OrderData.entropy_order]
  congr 1
  unfold pairs
  rw [sum_sigma]
  rfl

end
end RandomGrid.Tagged
