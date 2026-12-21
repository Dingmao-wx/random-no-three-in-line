import RandomGrid.Incidence

/-! The finite sum of the cubic dual tests with both error terms retained.
Each direction and projection level has its own nonnegative test value. -/
namespace RandomGrid.Tagged
open Real Finset Coupling
noncomputable section
variable {α : Type*} {n k r i : ℕ} {I : Finset α} {lines : α → Finset (Letter n)}
    {q η P U : ℝ}

def testSum (I : Finset α) (lines : α → Finset (Letter n)) (u : α → ℝ)
    (P : ℝ) (w : Letter n → ℝ) :=
  ∑ d ∈ I, (3*(u d)^2*(∑ x ∈ lines d, w x) - 2*(u d)^3 - 288*P*(u d)^2)

theorem LineFamily.test (L : LineFamily I lines (alphabet (grid n)))
    (p : Letter n → ℝ) (K : Letter n → Letter n → ℝ)
    (hp : ∀ x, 0 ≤ p x) (H : Step (alphabet (grid n)) p K)
    (hq : 1 < q) (hP : 0 ≤ P) (he : 0 < η) (hu : η < 1)
    (u : α → ℝ) (hU : 0 ≤ U) (ht : ∀ d ∈ I, u d ∈ Set.Icc (0:ℝ) U) :
    testSum I lines u P (retain p q P) ≤
      retainedMass (alphabet (grid n)) p K q P η +
      (288*U / offCost η) * increment (alphabet (grid n)) p (fun _ => 1) K := by
  let w := retain p q P
  let b := broken p K η
  have hw (x : Letter n) : 0 ≤ w x := (retain_range hq hP (hp x)).1
  have hb (d : α) : 0 ≤ Line.badMass (lines d) w Prod.fst b := by
    apply sum_nonneg
    intro x _
    apply sum_nonneg
    intro y _
    split
    · exact mul_nonneg (hw _) (hw _)
    · exact le_rfl
  have ha : testSum I lines u P w ≤
      ∑ d ∈ I, (Line.available (lines d) w Prod.fst b +
        144*U*Line.badMass (lines d) w Prod.fst b) := by
    apply sum_le_sum
    intro d hd
    have hh := Line.projection_line (lines d) w Prod.fst b hP (ht d hd).1
      (fun x _ => hw x) (fun x _ => site_cap (lines d) hq hP (fun y _ => hp y) x)
    linarith only [hh,mul_le_mul_of_nonneg_right (ht d hd).2 (hb d)]
  rw [sum_add_distrib,← mul_sum] at ha
  refine ha.trans (add_le_add (L.triple_sum w b hw) ?_)
  refine (mul_le_mul_of_nonneg_left (L.bad_sum w b hw) (by positivity : 0 ≤ 144*U)).trans ?_
  have hc := offCost_pos he hu
  rw [div_mul_eq_mul_div,le_div_iff₀ hc]
  have hh : offCost η * Line.badMass (alphabet (grid n)) w Prod.fst b ≤
      2 * increment (alphabet (grid n)) p (fun _ => 1) K :=
    broken_weight _ p K H hq hP he hu
  linarith only [mul_le_mul_of_nonneg_left hh hU]

def informationLoss (L : PrefixLaw (alphabet (grid n)) k) (i : ℕ) :=
  L.expect i (fun a => increment (alphabet (grid n)) (L.nextProb a)
    (fun _ => 1) (fun x => L.nextProb (x::a)))

theorem projected_step (L : LineFamily I lines (alphabet (grid n)))
    (hq : 1 < q) (hs : 0 < overlapSum (grid n) (layer (grid n) k) r q)
    (hn : 0 < n) (hi : i+2 < k) (hP : 0 ≤ P) (he : 0 < η) (hu : η < 1)
    (u : α → ℝ) (hU : 0 ≤ U) (ht : ∀ d ∈ I, u d ∈ Set.Icc (0:ℝ) U) :
    let M := gridLaw hq hs
    ((i:ℝ)+1) * (q*(1-η)^2 * (M.expect i
      (fun a => testSum I lines u P (retain (M.nextProb a) q P)) -
      (288*U/offCost η)*informationLoss M i)) ≤ G hq hs (i+2) - G hq hs (i+1) := by
  let M := gridLaw hq hs
  let c := 288*U/offCost η
  have hh : M.expect i (fun a => testSum I lines u P (retain (M.nextProb a) q P)) ≤
      M.expect i (tripleMass M q P η) + c * informationLoss M i := by
    have hh := M.expect_mono i (f := fun a => testSum I lines u P (retain (M.nextProb a) q P))
      (g := fun a => tripleMass M q P η a + c * increment (alphabet (grid n))
        (M.nextProb a) (fun _ => 1) (fun x => M.nextProb (x::a)))
      (fun a ha h => L.test (M.nextProb a) _ (M.next_nn a)
        (M.step (show i+1 < k by omega) ha h) hq hP he hu u hU ht)
    simp only [informationLoss,PrefixLaw.expect,mul_add,sum_add_distrib,mul_left_comm _ c,← mul_sum] at hh ⊢
    exact hh
  refine le_trans ?_ (retained_increment hq hs hn hi hu P)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (zero_le_one.trans hq.le) (sq_nonneg _))
  exact sub_le_iff_le_add.mpr hh

end
end RandomGrid.Tagged
