import RandomGrid.NormalIndex
import RandomGrid.SitePotential

/-! Assign the continuum test to the actual primitive line family. -/
namespace RandomGrid.Directions
open Real Finset Tagged Coupling
noncomputable section
variable {n : ℕ} {δ : ℝ}

def family (n : ℕ) (δ : ℝ) :=
  (indices n δ).map ⟨encode,encode_injective⟩

def location (d : Normal n δ) :=
  node n (high d) (low d) (base d).a (base d).b

def value (T : Test) (z : Index n δ) :=
  T z.1.1 (slopeY z.1) (location z.1 z.2) / count z.1

def assign (n : ℕ) (δ : ℝ) (T : Test) : PrimitiveLine → ℝ :=
  Function.extend encode (value (n := n) (δ := δ) T) (fun _ => 0)

theorem assign_encode (T : Test) (z : Index n δ) :
    assign n δ T (encode z) = value T z :=
  encode_injective.extend_apply _ _ _

theorem family_sum (T : Test) (f : PrimitiveLine → ℝ → ℝ) :
    ∑ a ∈ family n δ, f a (assign n δ T a) =
      ∑ d : Normal n δ, ∑ i ∈ range (count d), f (encode ⟨d,i⟩) (value T ⟨d,i⟩) := by
  rw [family,sum_map]
  simp only [Function.Embedding.coeFn_mk,assign_encode]
  exact indices_sum _

theorem ray_strict (l : Label) (x : Point n) {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) (1/2)) :
    ray l (embed x) y ∈ Set.Ico (-1:ℝ) 1 := by
  refine ⟨(ray_mem (embed_mem x) l hy).1,?_⟩
  obtain ⟨ha,hb⟩ := centre_range x.1
  obtain ⟨hc,hd⟩ := centre_range x.2
  obtain ⟨hy,hy'⟩ := hy
  have h₁ : 0 < 1-y := by linarith
  rcases l with ⟨s,m⟩
  cases s <;> cases m <;>
    simp only [ray,form,embed,Bool.false_eq_true,if_true,if_false,one_mul,neg_one_mul] <;>
    nlinarith [mul_pos h₁ (sub_pos.mpr hb),mul_pos h₁ (sub_pos.mpr hd),
      mul_pos h₁ (show 0 < 1 + centre x.2 by linarith)]

theorem site_index (d : Normal n δ) (x : Point n) :
    ∃ i ∈ range (count d), start d + i = (base d).value x ∧
      location d i = ray d.1 (embed x) (slopeY d) := by
  have hn := Nat.zero_lt_of_lt x.1.isLt
  have he : ray d.1 (embed x) (slopeY d) =
      levelZ n (high d) (low d) (base d).a (base d).b ((base d).value x) :=
    labelled_projection (normal_props d).1 (normal_props d).2.1
      (normal_props d).2.2.1 d.1.1 d.1.2 0 x
  have hmem := ray_strict d.1 x (slope_range d)
  rw [he] at hmem
  obtain ⟨i,hi,ht⟩ := level_mem hn (high_pos d) hmem
  refine ⟨i,hi,ht,?_⟩
  rw [location,node,ht,he]

theorem coefficient_eq (T : Test) (x : Letter n) (hx : x ∈ alphabet (grid n)) :
    coefficient (family n δ) (PrimitiveLine.sites n) (assign n δ T) x =
      siteSum n δ T (embed x.1) := by
  rw [coefficient, family_sum T (fun a u => if x ∈ PrimitiveLine.sites n a then 3*u^2 else 0),
    siteSum,← normals_sum,mul_sum]
  apply sum_congr rfl
  intro d _
  obtain ⟨i,hi,ht,hz⟩ := site_index d x.1
  have hmem (j : ℕ) : x ∈ PrimitiveLine.sites n (encode ⟨d,j⟩) ↔ i = j := by
    rw [PrimitiveLine.sites,mem_filter,and_iff_right hx]
    change (base d).value x.1 = start d + (j:ℤ) ↔ i = j
    rw [← ht,add_right_inj,Nat.cast_inj]
  rw [sum_eq_single_of_mem i hi]
  · rw [if_pos ((hmem i).mpr rfl)]
    simp only [value,hz,count,traceSq,Nat.cast_mul,Nat.cast_add,mul_pow,div_pow,div_eq_mul_inv,mul_inv_rev,inv_pow]
    ring
  · intro j _ hj
    rw [if_neg (mt (hmem j).mp (Ne.symm hj))]

end
end RandomGrid.Directions
