import RandomGrid.PairNormal
import RandomGrid.LineCap

/-! All primitive grid directions. The option value none is the
normal (0,1). Its lines cannot be encoded by a positive first entry. -/
namespace RandomGrid.Scan
open Directions Finset
noncomputable section
open scoped Classical

def axisX : PrimitiveLine := ⟨1,0,0,by decide,⟨1,0,by norm_num⟩⟩
def diagonalPlus : PrimitiveLine := ⟨1,1,0,by decide,⟨1,0,by norm_num⟩⟩
def diagonalMinus : PrimitiveLine := ⟨1,-1,0,by decide,⟨1,0,by norm_num⟩⟩

def normals (n : ℕ) : Finset PrimitiveLine :=
  (univ.image (base (n := n) (δ := 0))) ∪ {axisX,diagonalPlus,diagonalMinus}

abbrev Dir (n : ℕ) := Option ↥(normals n)
variable {n : ℕ}

def key (d : Dir n) (x : Point n) : ℤ :=
  match d with
  | none => x.2.val
  | some a => a.val.value x

def ht (d : Dir n) : ℕ :=
  match d with
  | none => 1
  | some a => a.val.height

def through (d : Dir n) (x : Point n) := univ.filter (fun y => key d y = key d x)

@[simp] theorem mem_through {d : Dir n} {x y : Point n} :
    y ∈ through d x ↔ key d y = key d x := by simp [through]

theorem base_height (d : Normal n 0) : (base d).height = high d := by
  have he := (normal_props d).2.1
  rcases d with ⟨⟨s,m⟩,p⟩
  cases s <;> cases m <;>
    simp [base,PrimitiveLine.labelled,PrimitiveLine.height,high,low] at * <;> omega

theorem ht_pos (d : Dir n) : 0 < ht d := by
  cases d with
  | none => exact Nat.zero_lt_one
  | some a => exact a.val.height_pos

theorem ht_le (hn : 0 < n) (d : Dir n) : ht d ≤ n := by
  rcases d with _|⟨a,ha⟩
  · exact hn
  change a.height ≤ n
  simp only [normals,mem_union,mem_image,mem_insert,mem_singleton] at ha
  rcases ha with ⟨d,_,rfl⟩|rfl|rfl|rfl
  · rw [base_height]
    exact full_high hn d
  all_goals exact hn

theorem level_zero (a : ↥(normals n)) : a.val.level = 0 := by
  rcases a with ⟨a,ha⟩
  simp only [normals,mem_union,mem_image,mem_insert,mem_singleton] at ha
  rcases ha with ⟨d,_,rfl⟩|rfl|rfl|rfl <;> rfl

theorem through_card (d : Dir n) (x : Point n) :
    ((through d x).card:ℝ) ≤ 2*n/(ht d:ℝ) := by
  have hn := Nat.zero_lt_of_lt x.1.isLt
  cases d with
  | none =>
    have he : (through none x).card ≤ n := by
      have hi : Set.InjOn (fun y : Point n => y.1) ↑(through none x) := by
        intro y hy z hz h
        have ht := (mem_through.mp hy).trans (mem_through.mp hz).symm
        change (y.2.val:ℤ) = z.2.val at ht
        exact Prod.ext h (Fin.ext (by exact_mod_cast ht))
      simpa using card_le_card_of_injOn (fun y : Point n => y.1) (t := univ) (fun _ _ => mem_univ _) hi
    simp only [ht,Nat.cast_one,div_one]
    linarith [(show ((through none x).card:ℝ) ≤ n by exact_mod_cast he),Nat.cast_nonneg (α := ℝ) n]
  | some a =>
    exact PrimitiveLine.point_cap_real n {a.val with level := a.val.value x}
      (ht_le hn (some a))

end
end RandomGrid.Scan
