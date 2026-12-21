import RandomGrid.LevelMesh
import RandomGrid.TestField

/-! Enumerate each signed primitive normal and each translated level once. -/
namespace RandomGrid.Directions
open Real Finset
noncomputable section

abbrev Normal (n : ℕ) (δ : ℝ) := Label × ↥(window n δ)
abbrev Index (n : ℕ) (δ : ℝ) := Σ _ : Normal n δ, ℕ

variable {n : ℕ} {δ : ℝ}

def high (d : Normal n δ) := d.2.val.1
def low (d : Normal n δ) := d.2.val.2
def count (d : Normal n δ) := n*(high d + low d)
def slopeY (d : Normal n δ) := normalY (high d) (low d)

theorem normal_props (d : Normal n δ) : 0 < low d ∧ low d < high d ∧
    (high d).Coprime (low d) ∧ exp (δ*logN n) < high d ∧
    (high d:ℝ) ≤ exp ((1-2*δ)*logN n) := mem_window.mp d.2.property

theorem high_pos (d : Normal n δ) : 0 < high d :=
  (normal_props d).1.trans (normal_props d).2.1

theorem slope_range (d : Normal n δ) : slopeY d ∈ Set.Icc (0:ℝ) (1/2) :=
  Set.Ioo_subset_Icc_self (normalY_range (normal_props d).1 (normal_props d).2.1)

def base (d : Normal n δ) : PrimitiveLine :=
  PrimitiveLine.labelled (normal_props d).1 (normal_props d).2.1
    (normal_props d).2.2.1 d.1.1 d.1.2 0

def start (d : Normal n δ) := firstLevel n (high d) (low d) (base d).a (base d).b
def encode (z : Index n δ) : PrimitiveLine :=
  { base z.1 with level := start z.1 + z.2 }
def indices (n : ℕ) (δ : ℝ) : Finset (Index n δ) :=
  univ.sigma (fun d => range (count d))

theorem base_unique (d e : Normal n δ) (ha : (base d).a = (base e).a)
    (hb : (base d).b = (base e).b) : d = e := by
  rcases d with ⟨⟨s,t⟩,⟨⟨h,j⟩,hp⟩⟩
  rcases e with ⟨⟨u,v⟩,⟨⟨k,i⟩,hq⟩⟩
  obtain ⟨hj,hh,_⟩ := mem_window.mp hp
  obtain ⟨hi,hk,_⟩ := mem_window.mp hq
  cases s <;> cases t <;> cases u <;> cases v <;>
    simp only [base,PrimitiveLine.labelled,high,low,Bool.false_eq_true,if_true,if_false,
      one_mul,neg_one_mul] at ha hb <;>
    simp <;> omega

theorem encode_injective : Function.Injective (encode (n := n) (δ := δ)) := by
  rintro ⟨d,i⟩ ⟨e,j⟩ he
  have ha := congrArg PrimitiveLine.a he
  have hb := congrArg PrimitiveLine.b he
  have hd := base_unique d e ha hb
  subst e
  have hi := congrArg PrimitiveLine.level he
  simp only [encode,add_right_inj,Nat.cast_inj] at hi
  subst j
  rfl

theorem indices_sum (f : Index n δ → ℝ) :
    ∑ z ∈ indices n δ, f z = ∑ d : Normal n δ, ∑ k ∈ range (count d), f ⟨d,k⟩ := by
  rw [indices,sum_sigma]

theorem normals_sum (F : LabelField) :
    ∑ d : Normal n δ, F d.1 (slopeY d) / ((high d:ℝ)+low d)^2 = total n δ F := by
  rw [Fintype.sum_prod_type,total]
  apply sum_congr rfl
  intro l _
  exact sum_attach (window n δ) (term (F l))

end
end RandomGrid.Directions
