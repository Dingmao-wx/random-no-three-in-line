import RandomGrid.FourLabels

/-! Uniform bounds for the test field evaluated on every grid site. -/
namespace RandomGrid.Directions
open Real Finset
noncomputable section

abbrev Test := Label → ℝ → ℝ → ℝ
def square : Set (ℝ × ℝ) := Set.Icc (-1:ℝ) 1 ×ˢ Set.Icc (-1:ℝ) 1
def ray (l : Label) (x : ℝ × ℝ) (y : ℝ) := form l.1 l.2 y x
def traceSq (T : Test) (x : ℝ × ℝ) : LabelField := fun l y => (T l y (ray l x y))^2
def potential (T : Test) (x : ℝ × ℝ) := 3*constant*average (traceSq T x)

structure Admissible (T : Test) (B K : ℝ) : Prop where
  bound : 0 ≤ B
  lip : 0 ≤ K
  range : ∀ l y, y ∈ Set.Icc (0:ℝ) (1/2) → ∀ z ∈ Set.Icc (-1:ℝ) 1, T l y z ∈ Set.Icc 0 B
  diff : ∀ l y, y ∈ Set.Icc (0:ℝ) (1/2) → ∀ z ∈ Set.Icc (-1:ℝ) 1,
    ∀ u ∈ Set.Icc (0:ℝ) (1/2), ∀ v ∈ Set.Icc (-1:ℝ) 1,
      |T l y z - T l u v| ≤ K*(|y-u|+|z-v|)

variable {n : ℕ} {x : ℝ × ℝ} {T : Test} {B K : ℝ}

theorem embed_mem (x : Point n) : embed x ∈ square :=
  ⟨⟨(centre_range _).1.le,(centre_range _).2.le⟩,⟨(centre_range _).1.le,(centre_range _).2.le⟩⟩

theorem ray_regular (hx : x ∈ square) (l : Label) : Regular (ray l x) 1 2 := by
  obtain ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩ := hx
  rcases l with ⟨s,m⟩
  refine ⟨by norm_num,by norm_num,?_,?_⟩
  · rintro y ⟨hy,hy'⟩
    have h₁ : y ≤ 1 := by linarith
    cases s <;> cases m <;>
      simp only [ray,form,Bool.false_eq_true,if_false,if_true,one_mul,neg_one_mul,abs_le] <;>
      constructor <;> nlinarith
  · intro y _ u _
    have h : ∀ c : ℝ, |c| ≤ 2 → |(y-u)*c| ≤ 2*|y-u| := by
      intro c hc'
      rw [abs_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right hc' (abs_nonneg _)
    cases s <;> cases m <;>
      simp only [ray,form,Bool.false_eq_true,if_false,if_true,one_mul,neg_one_mul]
    · convert h (x.2-x.1) (by rw [abs_le]; constructor <;> linarith) using 2
      ring
    · convert h (-x.2-x.1) (by rw [abs_le]; constructor <;> linarith) using 2
      ring
    · convert h (x.1-x.2) (by rw [abs_le]; constructor <;> linarith) using 2
      ring
    · convert h (x.1+x.2) (by rw [abs_le]; constructor <;> linarith) using 2
      ring

theorem ray_mem (hx : x ∈ square) (l : Label) {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) (1/2)) :
    ray l x y ∈ Set.Icc (-1:ℝ) 1 := abs_le.mp ((ray_regular hx l).norm y hy)

theorem Admissible.trace (ht : Admissible T B K) (hx : x ∈ square) (l : Label) :
    Regular (traceSq T x l) (B^2) (6*B*K) := by
  have hb := ht.bound
  have hk := ht.lip
  refine ⟨sq_nonneg _,by positivity,?_,?_⟩
  · intro y hy
    obtain ⟨ha,hc⟩ := ht.range l y hy _ (ray_mem hx l hy)
    rw [traceSq,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ ha hc _
  · intro y hy u hu
    have hy' := ray_mem hx l hy
    have hu' := ray_mem hx l hu
    obtain ⟨ha,hc⟩ := ht.range l y hy _ hy'
    obtain ⟨hd,he⟩ := ht.range l u hu _ hu'
    have hf := (ht.diff l y hy _ hy' u hu _ hu').trans (mul_le_mul_of_nonneg_left
      (add_le_add_left ((ray_regular hx l).diff y hy u hu) _) hk)
    rw [traceSq,traceSq,sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg ha hd)]
    refine (mul_le_mul (add_le_add hc he) hf (abs_nonneg _) (by positivity)).trans ?_
    exact le_of_eq (by ring)

end
end RandomGrid.Directions
