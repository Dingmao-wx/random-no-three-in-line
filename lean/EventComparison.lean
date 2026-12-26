import ConditionalEvents

/-! One event per observed value suffices for mean conditional total variation. -/
namespace Conditioning.Stein
open Finset Real Decouple
noncomputable section
open scoped Classical
variable {α β : Type*} [Fintype α] {p : ℝ}
  (m : Finset α → ℕ) (V : Finset α → β)

def event (D : Set β) (v : β) : ℝ := if v ∈ D then 1 else 0

theorem event_sum (p : ℝ) (D : ℕ → Set β) (Q : Set β → ℝ) :
    (∑ k ∈ observed m, (jointEvent p m V k (D k) - obsMass p m k * Q (D k))) =
      avg p univ (fun s => event (D (m s)) (V s)) -
      avg p univ (fun s => Q (D (m s))) := by
  simp only [jointEvent,obsMass,avg,sum_mul,← sum_sub_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro s hs
  rw [observed,sum_eq_single_of_mem (m s) (mem_image_of_mem m hs)]
  · simp [event]
  · intro k _ hk
    simp [Ne.symm hk]

theorem conditional_bound (hp : 0 < p) (hu : p < 1)
    {Q : (β → ℝ) → ℝ} {e : ℝ} (hc : Comparison p m V Q e) :
    averageTV p m V (fun D => Q (event D)) ≤ e := by
  unfold averageTV conditionalTV
  refine sum_event_sup _ (obsMass p m)
    (fun k D => jointEvent p m V k D / obsMass p m k - Q (event D))
    (obs_positive p m hp hu) ?_
  intro D
  have he := hc (fun i => event (D i)) (by
    intro i v
    simp only [event]
    split <;> norm_num)
  refine le_trans ?_ ((le_abs_self _).trans he)
  rw [← event_sum m V p D (fun D => Q (event D))]
  refine (sum_congr rfl fun k hk => ?_).le
  rw [mul_sub,mul_div_cancel₀ _ (obs_positive p m hp hu k hk).ne']

end
end Conditioning.Stein
