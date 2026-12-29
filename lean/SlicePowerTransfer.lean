import SliceThinning
import SliceConstant

/-! A one-sided transfer using a binomial sample with slightly smaller mean. -/
namespace SliceLaw
open Finset Conditioning Conditioning.Slices Filter Topology
noncomputable section

theorem half_transfer {α : Type*} [DecidableEq α] {V : Finset α}
    {m : ℕ} {p δ : ℝ} {f : Finset α → ℝ}
    (hf : Deletion f) (hm : m ≤ V.card) (pm : 0 < m)
    (hp : 0 ≤ p) (hu : p ≤ 1) (hd : 0 < δ) (hs : (V.card:ℝ)*p+δ ≤ m)
    (ratio : 3/4 ≤ V.card*p/m) (err : penalty m δ (V.card*p) ≤ 1/4)
    {q : ℕ} (hq : 0 < q) :
    avg V m (fun S => (f S)^q) ≤ 2^q * Decouple.avg p V (fun S => (f S)^q) := by
  have a := truncated_lower hm hp hu hd hs
  have b : (1:ℝ) ≤ m := by exact_mod_cast pm
  have pos : (0:ℝ) < m := by linarith
  have lo : 1 ≤ 2*(Decouple.avg p V (truncatedSize m) / m) := by
    rw [← mul_div_assoc,le_div_iff₀ pos]
    linarith [(le_div_iff₀ pos).mp ratio]
  have nn : 0 ≤ avg V m (fun S => (f S)^q) :=
    mul_nonneg (by positivity : 0 ≤ (V.card.choose m : ℝ)⁻¹)
      (sum_nonneg fun S _ => pow_nonneg (hf.nn S) _)
  have e := one_le_pow₀ lo (n := q)
  rw [mul_pow] at e
  refine (le_mul_of_one_le_left nn e).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mixture_power hf hm pm hp hu q hq) (by positivity)

theorem bracket_transfer {β : ℕ → Type*} [∀ i, DecidableEq (β i)]
    {V : ∀ i, Finset (β i)} {M : ℕ → ℕ} {lo hi δ : ℕ → ℝ}
    (h : Bracket V M lo hi δ) {F : ∀ i, Finset (β i) → ℝ}
    (hf : ∀ i, Deletion (F i)) {q : ℕ} (hq : 0 < q) :
    ∀ᶠ i in atTop, avg (V i) (M i) (fun S => (F i S)^q) ≤
      2^q * Decouple.avg (lo i) (V i) (fun S => (F i S)^q) := by
  filter_upwards [h.valid, h.left.eventually_const_lt (show (3:ℝ)/4 < 1 by norm_num),
    h.left_err.eventually_lt_const (show (0:ℝ) < 1/4 by norm_num)] with i ok rat err
  obtain ⟨pm,hm,hd,hp,_,hs,_⟩ := ok
  exact half_transfer (hf i) hm pm hp.1 hp.2 hd hs rat.le err.le hq

theorem power_factorial (j : ℕ) {q : ℕ} (hq : 0 < q) :
    (j:ℝ)^q ≤ (q:ℝ)^q * (1+(j.descFactorial q:ℝ)) := by
  by_cases h : q ≤ j
  · have p : 0 < (q:ℝ) := by positivity
    have lo := power_lower h
    rw [div_pow,div_le_iff₀ (by positivity)] at lo
    rw [mul_comm] at lo
    refine lo.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have c : (j.choose q:ℝ) ≤ j.descFactorial q := by
      exact_mod_cast Nat.choose_le_descFactorial j q
    linarith
  · exact (pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ j)
      (by exact_mod_cast le_of_not_ge h : (j:ℝ) ≤ q) q).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))

end
end SliceLaw
