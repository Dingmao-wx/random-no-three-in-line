import SlicePadding
import SliceCube
import EdgeEnsemble

/-! Finite inequality conditional on the full sample and on its deletion pool. -/
namespace SliceLaw
open Finset SliceTree
noncomputable section
open scoped Classical
variable {α β : Type*} [DecidableEq α] [Fintype β]

def factor (l a s r q : ℕ) : ℝ :=
  (l.choose q : ℝ)⁻¹ * 2^q * ((↑(s + nodes r q) : ℝ) / rho l a q s)^q

theorem nonzero_cube (A : β → Finset α) (W : β → Finset (Finset α))
    (g : Finset β → ℝ) (Q : Finset α)
    (nz : cube (fun D => g (labels A W D)) Q ≠ 0) :
    ∀ y ∈ Q, ∃ i, Changes (A i) (W i) Q y := by
  intro y hy
  by_contra h
  apply nz
  have sub (D : Finset α) (hd : D ⊆ Q.erase y) :
      labels A W (insert y D) = labels A W D := by
    ext i
    rw [mem_labels,mem_labels]
    by_contra bad
    apply h
    have hn : y ∉ D := fun m => (mem_erase.mp (hd m)).1 rfl
    refine ⟨i,insert y D,insert_subset hy (hd.trans (erase_subset _ _)),
      mem_insert_self _ _, ?_⟩
    rwa [erase_insert hn]
  have hc : cube (fun D => g (labels A W D)) (insert y (Q.erase y)) = 0 :=
    EdgeEnsemble.cube_cancel (Q.erase y) y (not_mem_erase _ _)
      (fun D => g (labels A W D)) (fun D hd => congrArg g (sub D hd))
  rwa [insert_erase hy] at hc

omit [DecidableEq α] [Fintype β] in
theorem abs_cube (Q : Finset α) (f : Finset α → ℝ) (b : ∀ D, |f D| ≤ 1) :
    |cube f Q| ≤ (2:ℝ)^Q.card := by
  unfold cube
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _D ∈ Q.powerset, (1:ℝ) := by
      refine sum_le_sum fun D _ => ?_
      simpa only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] using b D
    _ = _ := by simp

theorem pool_bound (A : β → Finset α) (W : β → Finset (Finset α))
    (R : Finset α) {s r q a : ℕ}
    (hs : ∀ i, (A i).card ≤ s) (hr : ∀ i, ∀ e ∈ W i, e.card ≤ r)
    (hq : q ≤ a) (h : a+s ≤ R.card) (g : Finset β → ℝ) (b : ∀ I, |g I| ≤ 1) :
    |avg R q (cube (fun D => g (labels A W D)))| ≤
      factor R.card a s r q * avg R a (fun D => ((labels A W D).card : ℝ)^q) := by
  let f := fun D => g (labels A W D)
  let C := (R.powersetCard q).filter (fun Q => cube f Q ≠ 0)
  let I := possible A W R q
  have count : C.card ≤ (I.card * (s + nodes r q))^q := by
    refine pool_count A W s r q hs hr R I ?_ C ?_
    · exact fun i D sub le hi => mem_filter.mpr ⟨mem_univ _,D,sub,le,hi⟩
    intro Q hQ
    obtain ⟨m,nz⟩ := mem_filter.mp hQ
    obtain ⟨sub,c⟩ := mem_powersetCard.mp m
    exact ⟨sub,c,nonzero_cube A W g Q nz⟩
  have total : (∑ Q ∈ R.powersetCard q, |cube f Q|) ≤
      ((I.card : ℝ) * (↑(s + nodes r q) : ℝ))^q * 2^q := by
    have eq : ∑ Q ∈ C, |cube f Q| = ∑ Q ∈ R.powersetCard q, |cube f Q| := by
      apply sum_filter_of_ne
      exact fun Q _ hQ => fun e => hQ (by simp [e])
    rw [← eq]
    calc
      _ ≤ ∑ _Q ∈ C, (2:ℝ)^q := by
        apply sum_le_sum
        intro Q hQ
        have c := (mem_powersetCard.mp (mem_filter.mp hQ).1).2
        exact (abs_cube Q f (fun D => b _)).trans (by rw [c])
      _ = (C.card : ℝ) * 2^q := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by positivity)
  have p := rho_pos h hq
  have cp : 0 ≤ factor R.card a s r q := by unfold factor; positivity
  refine (abs_avg R q (cube f)).trans ?_
  unfold avg
  refine (mul_le_mul_of_nonneg_left total (by positivity :
    0 ≤ (R.card.choose q : ℝ)⁻¹)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pool_moment A W R hs hq h) cp)
  unfold factor
  change _ ≤ _ * ((I.card : ℝ) * rho R.card a q s)^q
  rw [mul_assoc _ (_ ^ q) (_ ^ q),← mul_pow (_ / _) _,
    show (↑(s + nodes r q) : ℝ) / rho R.card a q s *
      ((I.card : ℝ) * rho R.card a q s) =
      (I.card : ℝ) * ↑(s + nodes r q) by field_simp; ring]
  exact le_of_eq (by ring)

end
end SliceLaw
