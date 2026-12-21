import RandomGrid.Primitive

/-! Grid cell centres, the four labelled forms, and the exact spacing
of translated levels. No approximation is used in this module. -/
namespace RandomGrid
open Real

noncomputable section
def centre {n : ℕ} (a : Fin n) := (2 * (a.val:ℝ) + 1) / n - 1

def embed {n : ℕ} (x : Point n) := (centre x.1,centre x.2)

def area (x y z : ℝ × ℝ) :=
  (y.1-x.1)*(z.2-x.2) - (y.2-x.2)*(z.1-x.1)

theorem centre_range {n : ℕ} (a : Fin n) : centre a ∈ Set.Ioo (-1:ℝ) 1 := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt a.isLt
  have ha : (a.val:ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt a.isLt
  unfold centre
  have h₁ : 0 < (2 * (a.val:ℝ) + 1) / n := by positivity
  have h₂ : (2 * (a.val:ℝ) + 1) / n < 2 := (div_lt_iff₀ hn).mpr (by linarith)
  exact ⟨by linarith,by linarith⟩

theorem area_embed {n : ℕ} (x y z : Point n) :
    area (embed x) (embed y) (embed z) = 4 / (n:ℝ)^2 * (det x y z:ℝ) := by
  simp only [area,embed,centre,det]
  push_cast
  ring

theorem area_zero {n : ℕ} (x y z : Point n) :
    area (embed x) (embed y) (embed z) = 0 ↔ det x y z = 0 := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt x.1.isLt
  rw [area_embed,mul_eq_zero]
  simp [show 4 / (n:ℝ)^2 ≠ 0 by positivity]

def form (swap minus : Bool) (y : ℝ) (x : ℝ × ℝ) :=
  (if swap then y else 1-y)*x.1 + (if minus then -1 else 1) *
    (if swap then 1-y else y)*x.2

def normalY (h j : ℕ) := (j:ℝ)/((h:ℝ)+j)

theorem normalY_range {h j : ℕ} (hj : 0 < j) (hh : j < h) :
    normalY h j ∈ Set.Ioo (0:ℝ) (1/2) := by
  have hc : (j:ℝ) < h := by exact_mod_cast hh
  unfold normalY
  exact ⟨by positivity,(div_lt_iff₀ (by positivity)).mpr (by linarith)⟩

def levelZ (n h j : ℕ) (a b t : ℤ) :=
  ((2*(t:ℝ)+a+b)/n - ((a:ℝ)+b))/((h:ℝ)+j)

theorem level_spacing (n h j : ℕ) (a b t : ℤ) :
    levelZ n h j a b (t+1) - levelZ n h j a b t = 2 / (n*((h:ℝ)+j)) := by
  rw [div_mul_eq_div_div]
  unfold levelZ
  push_cast
  ring

theorem labelled_projection {n h j : ℕ} (hj : 0 < j) (hh : j < h) (hc : h.Coprime j)
    (swap minus : Bool) (t : ℤ) (x : Point n) :
    let d := PrimitiveLine.labelled hj hh hc swap minus t
    form swap minus (normalY h j) (embed x) =
      levelZ n h j d.a d.b (d.value x) := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt x.1.isLt
  have hm : (0:ℝ) < (h:ℝ)+j := by positivity
  cases swap <;> cases minus <;>
    simp only [PrimitiveLine.labelled,form,normalY,embed,centre,levelZ,PrimitiveLine.value,
      Bool.false_eq_true,if_false,if_true] <;> push_cast <;> field_simp <;> ring

end
end RandomGrid
