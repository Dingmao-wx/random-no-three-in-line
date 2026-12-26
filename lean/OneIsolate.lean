import Persistence
import VoidWindow

namespace Conditioning
open Finset
variable {α : Type*} [DecidableEq α] (H : Finset (Finset α))

def oneSets (v : Finset α) (j : ℕ) :=
  (v.powersetCard j).filter fun s => (iso H s).card = 1

noncomputable def oneMass (v : Finset α) (j : ℕ) : ℝ :=
  ((oneSets H v j).card : ℝ) / v.card.choose j

theorem insert_available {v d : Finset α} {x : α}
    (hd : core H d = d) (hx : x ∈ available H v d) :
    core H (insert x d) = d ∧ iso H (insert x d) = {x} := by
  obtain ⟨hv, hi⟩ := mem_filter.mp hx
  have hn := (mem_sdiff.mp hi).2
  have he : core H (insert x d) = d := by
    apply Subset.antisymm
    · intro y hy
      exact (mem_insert.mp (core_sub H _ hy)).resolve_left (fun h => hn (h ▸ hy))
    · exact (show d ⊆ core H d by rw [hd]).trans (core_mono H (subset_insert x d))
  refine ⟨he, ?_⟩
  rw [iso, he]
  ext y
  rw [mem_sdiff, mem_insert, mem_singleton]
  exact ⟨fun h => h.1.resolve_right h.2, fun h => ⟨Or.inl h, h.symm ▸ (mem_sdiff.mp hv).2⟩⟩

theorem one_count (v : Finset α) (j : ℕ) :
    (∑ d ∈ voidSets H v j, (available H v d).card) = (oneSets H v (j+1)).card := by
  let A := (voidSets H v j).sigma fun d => available H v d
  have ha : A.card = ∑ d ∈ voidSets H v j, (available H v d).card := card_sigma _ _
  rw [← ha]
  refine card_bij (fun p _ => insert p.2 p.1) ?_ ?_ ?_
  · rintro ⟨d,x⟩ h
    obtain ⟨hd, hx⟩ := mem_sigma.mp h
    obtain ⟨hv, hc⟩ := mem_filter.mp hd
    obtain ⟨hs, hj⟩ := mem_powersetCard.mp hv
    obtain ⟨hxt, hxd⟩ := mem_sdiff.mp (mem_filter.mp hx).1
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hxt hs, ?_⟩, ?_⟩
    · rw [card_insert_of_not_mem hxd, hj]
    · rw [(insert_available H hc hx).2, card_singleton]
  · rintro ⟨d,x⟩ h ⟨f,y⟩ g eq
    obtain ⟨hd,hx⟩ := mem_sigma.mp h
    obtain ⟨hf,hy⟩ := mem_sigma.mp g
    have a := insert_available H (mem_filter.mp hd).2 hx
    have b := insert_available H (mem_filter.mp hf).2 hy
    change insert x d = insert y f at eq
    have hdf := a.1.symm.trans ((congrArg (core H) eq).trans b.1)
    have hxy := a.2.symm.trans ((congrArg (iso H) eq).trans b.2)
    have xy : x = y := by simpa using hxy
    cases hdf
    cases xy
    rfl
  · intro s hs
    obtain ⟨hs, hi⟩ := mem_filter.mp hs
    obtain ⟨hsv, hsj⟩ := mem_powersetCard.mp hs
    obtain ⟨x,hx⟩ := card_eq_one.mp hi
    have hm : x ∈ s \ core H s := by change x ∈ iso H s; rw [hx]; simp
    obtain ⟨hxs,hxc⟩ := mem_sdiff.mp hm
    have eq : insert x (core H s) = s := by
      have h := rebuild H s
      rw [hx, show core H s ∪ {x} = insert x (core H s) by ext; simp [or_comm]] at h
      exact h
    have hj : (core H s).card = j := by
      have hc := card_insert_of_not_mem hxc
      rw [eq, hsj] at hc
      omega
    refine ⟨⟨core H s,x⟩, mem_sigma.mpr ⟨mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨(core_sub H s).trans hsv,hj⟩,core_fixed H s⟩,
      mem_filter.mpr ⟨mem_sdiff.mpr ⟨hsv hxs,hxc⟩, ?_⟩⟩, eq⟩
    rw [eq, hx]
    simp

/-- The entire loss over k steps is bounded using just the one-isolate
probability at the first step. This includes zero void mass. -/
theorem one_loss {v : Finset α} {j k : ℕ} (hj : j < v.card) (hk : j+k ≤ v.card) :
    voidMass H v j - (k : ℝ) / (j+1 : ℝ) * oneMass H v (j+1) ≤
      voidMass H v (j+k) := by
  let g : ℝ := (voidSets H v j).card
  let n : ℝ := (v.card-j : ℕ)
  let a : ℝ := (oneSets H v (j+1)).card
  have hn : 0 < n := by unfold n; exact_mod_cast (show 0 < v.card-j by omega)
  have hj' : 0 < (j+1 : ℝ) := by positivity
  have h0 : 0 < (v.card.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hj.le
  have h1 : 0 < (v.card.choose (j+1) : ℝ) := by exact_mod_cast Nat.choose_pos hj
  have key : (v.card.choose (j+1) : ℝ) * (j+1 : ℝ) = (v.card.choose j : ℝ) * n := by
    unfold n
    exact_mod_cast Nat.choose_succ_right_eq v.card j
  by_cases hg : g = 0
  · unfold voidMass oneMass
    change g / _ - _ ≤ _
    rw [hg, zero_div]
    exact le_trans (sub_nonpos.mpr (by positivity)) (by positivity)
  let r := (k : ℝ)*a/(n*g)
  have hb : (k : ℝ) * (∑ d ∈ voidSets H v j, ((available H v d).card : ℝ)) ≤
      r * n * g := by
    rw [← Nat.cast_sum, one_count, mul_assoc, show r * (n*g) = (k : ℝ)*a from
      div_mul_cancel₀ _ (mul_ne_zero hn.ne' hg)]
  refine le_trans ?_ (persistence H hj hk (Subset.refl _) hb)
  unfold voidMass oneMass
  change g / _ - (k : ℝ) / _ * (a / _) ≤ (1-r) * (g / _)
  have eq : (k : ℝ) / (j+1 : ℝ) * (a / v.card.choose (j+1)) =
      r * (g / v.card.choose j) := by
    rw [div_mul_div_comm, mul_comm (j+1 : ℝ), key]
    unfold r
    field_simp
    ring
  rw [eq, sub_mul, one_mul]

/-- Even a constant-factor comparison at level one is sufficient.
No separate good starting family or lower bound on the void mass is needed. -/
theorem stay_of_one {v : Finset α} {j k : ℕ} (hj : j < v.card) (hk : j+k ≤ v.card)
    {z e L : ℝ} (hz : 0 < z)
    (compare : oneMass H v (j+1) ≤ L * (voidMass H v j + z))
    (small : (k : ℝ) / (j+1 : ℝ) * L ≤ e) :
    (1-e) * (voidMass H v j / z) - e ≤ voidMass H v (j+k) / z := by
  have hp : 0 ≤ voidMass H v j := by unfold voidMass; positivity
  have h := mul_le_mul_of_nonneg_left compare (show 0 ≤ (k : ℝ) / (j+1 : ℝ) by positivity)
  have h' := mul_le_mul_of_nonneg_right small (add_nonneg hp hz.le)
  rw [← mul_div_assoc, sub_le_iff_le_add, div_le_iff₀ hz, add_mul, div_mul_cancel₀ _ hz.ne']
  linarith [one_loss H hj hk]

noncomputable def levelProb (v : Finset α) (s i : ℕ) : ℝ :=
  (((v.powersetCard s).filter fun d => (iso H d).card = i).card : ℝ) / v.card.choose s

theorem level_total (v : Finset α) {s : ℕ} (hs : s ≤ v.card) (t : Finset ℕ) :
    (∑ i ∈ t, levelProb H v s i) ≤ 1 := by
  have key : (∑ i ∈ t, ((v.powersetCard s).filter fun d => (iso H d).card = i).card)
      ≤ v.card.choose s := by
    have eq : ∀ i, ((v.powersetCard s).filter fun d => (iso H d).card = i).card =
        ∑ d ∈ v.powersetCard s, if (iso H d).card = i then 1 else 0 := by
      intro i
      rw [← sum_filter]
      simp
    simp only [eq]
    rw [sum_comm, ← card_powersetCard, show (v.powersetCard s).card = ∑ _d ∈ v.powersetCard s, (1 : ℕ) by simp]
    apply sum_le_sum
    intro d hd
    simp [eq_comm]
    split <;> simp
  unfold levelProb
  simp only [div_eq_mul_inv]
  rw [← sum_mul, ← Nat.cast_sum, ← div_eq_mul_inv]
  exact (div_le_one (by exact_mod_cast Nat.choose_pos hs)).mpr (by exact_mod_cast key)

theorem stay_from_level {v : Finset α} {j k : ℕ} (hj : j < v.card) (hk : j+k ≤ v.card)
    {z e w : ℝ} (hz : 0 < z) (he : e ≤ 1) (hw : 0 ≤ w)
    (upper : levelProb H v (j+1) 1 ≤ w * ((1+e)*(voidMass H v j/z)+e))
    (small : (k : ℝ) / (j+1 : ℝ) * (2*w/z) ≤ e) :
    (1-e) * (voidMass H v j / z) - e ≤ voidMass H v (j+k) / z := by
  apply stay_of_one H hj hk hz _ small
  refine le_trans upper ?_
  have hp : 0 ≤ voidMass H v j := by unfold voidMass; positivity
  have aux : (1+e)*(voidMass H v j/z)+e ≤ 2*(voidMass H v j/z+1) := by
    linarith [mul_le_mul_of_nonneg_right he (div_nonneg hp hz.le)]
  refine (mul_le_mul_of_nonneg_left aux hw).trans (le_of_eq ?_)
  field_simp
  ring

/-- A fixed-size normalization criterion with no persistence input.
The upper comparison is parametrized by starting size s and level i. -/
theorem void_from_sparse_levels {v : Finset α} {j T : ℕ} (ht : 1 ≤ T) (htj : T ≤ j)
    (hv : j+T ≤ v.card) {z e : ℝ} (hz : 0 < z) (he : 0 ≤ e) (hs : e ≤ 1/8)
    (w : ℕ → ℝ) (hw : ∀ i ≤ T, 0 ≤ w i)
    (wlo : 1-e ≤ ∑ i ∈ range (T+1), w i) (whi : (∑ i ∈ range (T+1), w i) ≤ 1)
    (tail : 1-e ≤ ∑ i ∈ range (T+1), levelProb H v j i)
    (small : (T : ℝ) / ((j-T : ℕ) + 1 : ℝ) * (2*w 1/z) ≤ e)
    (lower : ∀ i ≤ T, w i * ((1-e)*(voidMass H v (j+T-i)/z)-e) ≤
      levelProb H v (j+T) i)
    (upper : ∀ s, j-T ≤ s → s ≤ j → ∀ i ≤ T, s+i = j ∨ i = 1 →
      levelProb H v (s+i) i ≤ w i * ((1+e)*(voidMass H v s/z)+e)) :
    |voidMass H v j/z - 1| ≤ 8*e := by
  have step : ∀ s, j-T ≤ s → s ≤ j → ∀ k ≤ T,
      (1-e)*(voidMass H v s/z)-e ≤ voidMass H v (s+k)/z := by
    intro s hlo hhi k hk
    refine stay_from_level H (by omega) (by omega) hz (by linarith) (hw 1 ht)
      (upper s hlo hhi 1 ht (Or.inr rfl)) ?_
    apply le_trans _ small
    have hw1 := hw 1 ht
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact div_le_div₀ (by positivity) (by exact_mod_cast hk)
      (by positivity) (by exact_mod_cast Nat.add_le_add_right hlo 1)
  have c : VoidWindow (voidMass H v j/z) e := {
    t := range (T+1)
    w := w
    F := fun i => voidMass H v (j+T-i)/z
    B := fun i => voidMass H v (j-i)/z
    P := levelProb H v (j+T)
    Q := levelProb H v j
    x0 := by unfold voidMass; positivity
    w0 := fun i hi => hw i (Nat.le_of_lt_succ (mem_range.mp hi))
    wlo := wlo
    whi := whi
    phi := level_total H v hv _
    qlo := tail
    forward := by
      intro i hi
      have hi' := mem_range.mp hi
      rw [show j+T-i = j+(T-i) by omega]
      exact step j (by omega) le_rfl _ (by omega)
    backward := by
      intro i hi
      have hi' := mem_range.mp hi
      have aux := step (j-i) (by omega) (by omega) i (by omega)
      rw [Nat.sub_add_cancel (show i ≤ j by omega)] at aux
      exact sub_le_iff_le_add.mp aux
    lower := fun i hi => lower i (Nat.le_of_lt_succ (mem_range.mp hi))
    upper := by
      intro i hi
      have hi' := mem_range.mp hi
      have aux := upper (j-i) (by omega) (by omega) i (by omega) (Or.inl (by omega))
      rw [Nat.sub_add_cancel (show i ≤ j by omega)] at aux
      exact aux
  }
  exact c.bound he hs

theorem void_from_levels {v : Finset α} {j T : ℕ} (ht : 1 ≤ T) (htj : T ≤ j)
    (hv : j+T ≤ v.card) {z e : ℝ} (hz : 0 < z) (he : 0 ≤ e) (hs : e ≤ 1/8)
    (w : ℕ → ℝ) (hw : ∀ i ≤ T, 0 ≤ w i)
    (wlo : 1-e ≤ ∑ i ∈ range (T+1), w i) (whi : (∑ i ∈ range (T+1), w i) ≤ 1)
    (tail : 1-e ≤ ∑ i ∈ range (T+1), levelProb H v j i)
    (small : (T : ℝ) / ((j-T : ℕ) + 1 : ℝ) * (2*w 1/z) ≤ e)
    (lower : ∀ i ≤ T, w i * ((1-e)*(voidMass H v (j+T-i)/z)-e) ≤
      levelProb H v (j+T) i)
    (upper : ∀ s, j-T ≤ s → s ≤ j → ∀ i ≤ T,
      levelProb H v (s+i) i ≤ w i * ((1+e)*(voidMass H v s/z)+e)) :
    |voidMass H v j/z - 1| ≤ 8*e :=
  void_from_sparse_levels H ht htj hv hz he hs w hw wlo whi tail small lower
    (fun s a b i hi _ => upper s a b i hi)

end Conditioning
