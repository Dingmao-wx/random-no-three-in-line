import DeletionSlices

/-! Central moments of the sample size from the Bernoulli recursion. -/
namespace Conditioning.Slices
open Finset Decouple
noncomputable section
variable {α : Type*} [DecidableEq α] {v : Finset α} {f : Finset α → ℝ}
  {j m : ℕ} {p : ℝ}


def central (v : Finset α) (p : ℝ) (k : ℕ) :=
  avg p v fun s => ((s.card:ℝ)-v.card*p)^k

theorem central_step {x : α} (hx : x ∉ v) (p : ℝ) (k : ℕ) :
    central (insert x v) p k =
      avg p v (fun s => (1-p)*(((s.card:ℝ)-v.card*p)-p)^k +
        p*(((s.card:ℝ)-v.card*p)+(1-p))^k) := by
  rw [central,avg_insert hx,← avg_linear]
  apply avg_congr
  intro s hs
  have hn : x ∉ s := fun h => hx (hs h)
  rw [put,card_insert_of_not_mem hx,card_insert_of_not_mem hn]
  push_cast
  ring

theorem central_exact (v : Finset α) (p : ℝ) :
    central v p 1 = 0 ∧ central v p 2 = v.card * (p*(1-p)) ∧
    central v p 4 = 3*((v.card:ℝ)*(p*(1-p)))^2 +
      v.card*(p*(1-p))*(1-6*(p*(1-p))) := by
  induction v using Finset.induction_on with
  | empty => simp [central,avg]
  | @insert x v hx ih =>
    obtain ⟨h₁,h₂,h₄⟩ := ih
    rw [central_step hx,central_step hx,central_step hx,card_insert_of_not_mem hx]
    push_cast
    refine ⟨?_,?_,?_⟩
    · refine Eq.trans ?_ h₁
      apply avg_congr; intros; ring
    · have h := avg_linear p v 1 (p*(1-p)) (fun s => ((s.card:ℝ)-v.card*p)^2) (fun _ => 1)
      rw [avg_const,show avg p v (fun s => ((s.card:ℝ)-v.card*p)^2) = _ from h₂] at h
      refine Eq.trans ?_ (h.trans (by ring))
      apply avg_congr; intros; ring
    · let t := p*(1-p)
      let a := 4*t*(1-2*p)
      let b := t*(1-3*t)
      let F := fun s : Finset α => (s.card:ℝ)-v.card*p
      refine Eq.trans (b := avg p v (fun s =>
        1*(1*(F s)^4+(6*t)*(F s)^2)+1*(a*(F s)^1+b*1))) ?_ ?_
      · apply avg_congr; intros; unfold F a b t; ring
      rw [avg_linear,avg_linear,avg_linear,avg_const]
      change 1*(1*central v p 4+6*t*central v p 2)+1*(a*central v p 1+b*1) = _
      rw [h₁,h₂,h₄]
      unfold a b t
      ring

theorem size_expectation (v : Finset α) (p : ℝ) :
    avg p v (fun s => (s.card:ℝ)) = v.card*p := by
  have h := (central_exact v p).1
  have he := avg_linear p v 1 (-((v.card:ℝ)*p)) (fun s => (s.card:ℝ)) (fun _ => 1)
  rw [avg_const] at he
  have hh : central v p 1 = 1*avg p v (fun s => (s.card:ℝ)) + -(v.card*p)*1 := by
    refine Eq.trans ?_ he
    apply avg_congr; intros; ring
  linarith

theorem fourth_bound (v : Finset α) (hp : 0 ≤ p) (hu : p ≤ 1) :
    central v p 4 ≤ 3*((v.card:ℝ)*p)^2+v.card*p := by
  rw [(central_exact v p).2.2]
  have hq := sub_nonneg.mpr hu
  have ht : (v.card:ℝ)*(p*(1-p)) ≤ v.card*p :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hp (by linarith)) (by positivity)
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht 2) (by norm_num))
    ((mul_le_of_le_one_right (by positivity) (by nlinarith [mul_nonneg hp hq])).trans ht)

end
end Conditioning.Slices
