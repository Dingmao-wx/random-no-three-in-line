import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Finset

namespace TransversalRows

variable {ι Ω : Type*} [Fintype Ω]

section Projections

variable [DecidableEq ι]

/-- Transfer all agreement tests to products of affine factors. The index
    ω may range over ordered pairs of distinct edges or over competitors
    of a fixed edge. No independence of the coordinates is assumed. -/
theorem agreement_transfer (rows : Finset ι) (w : Ω → ℝ) (x : Ω → ι → ℝ)
    (a u b : ι → ℝ) (D : ℝ)
    (hu : ∀ i, 0 ≤ u i) (hb : ∀ i, 0 ≤ b i)
    (h : ∀ s ⊆ rows, (∑ ω, w ω * ∏ i ∈ s, x ω i) ≤ D * ∏ i ∈ s, a i) :
    (∑ ω, w ω * ∏ i ∈ rows, (u i * x ω i + b i)) ≤
      D * ∏ i ∈ rows, (u i * a i + b i) := by
  simp only [prod_add, prod_mul_distrib, mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun s hs => ?_
  have hp := mul_le_mul_of_nonneg_right (h s (mem_powerset.mp hs))
    (mul_nonneg (prod_nonneg (s := s) fun i _ => hu i)
      (prod_nonneg (s := rows \ s) fun i _ => hb i))
  rw [sum_mul] at hp
  convert hp using 1
  · exact sum_congr rfl fun ω _ => by ring
  · ring

/-- The endpoint test sets all factors off s to one. -/
theorem endpoint_product (rows s : Finset ι) (hs : s ⊆ rows) (x : ι → ℝ) :
    (∏ i ∈ rows, ((if i ∈ s then (1 : ℝ) else 0) * x i +
        (if i ∈ s then (0 : ℝ) else 1))) = ∏ i ∈ s, x i := by
  rw [← prod_subset hs (f := fun i => (if i ∈ s then (1 : ℝ) else 0) * x i +
    (if i ∈ s then (0 : ℝ) else 1)) (by intro i _ hi; simp [hi])]
  exact prod_congr rfl fun i hi => by simp [hi]

theorem agreement_iff (rows : Finset ι) (w : Ω → ℝ) (x : Ω → ι → ℝ)
    (a : ι → ℝ) (D : ℝ) :
    (∀ s ⊆ rows, (∑ ω, w ω * ∏ i ∈ s, x ω i) ≤ D * ∏ i ∈ s, a i) ↔
    (∀ u b : ι → ℝ, (∀ i, 0 ≤ u i) → (∀ i, 0 ≤ b i) →
      (∑ ω, w ω * ∏ i ∈ rows, (u i * x ω i + b i)) ≤
        D * ∏ i ∈ rows, (u i * a i + b i)) := by
  constructor
  · intro h u b hu hb
    exact agreement_transfer rows w x a u b D hu hb h
  · intro h s hs
    have ht := h (fun i => if i ∈ s then 1 else 0)
      (fun i => if i ∈ s then 0 else 1)
      (by intro i; by_cases hi : i ∈ s <;> simp [hi]) (by intro i; by_cases hi : i ∈ s <;> simp [hi])
    simpa only [endpoint_product rows s hs] using ht

end Projections

/-- Rewriting the ordered distinct-pair bound as projection variance.
    m is the size of the whole target alphabet, including empty fibres. -/
theorem projection_variance (n m δ : ℝ) (h : Ω → ℝ)
    (hm : m ≠ 0) (hcard : (Fintype.card Ω : ℝ) = m) (hs : ∑ v, h v = n) :
    (∑ v, (h v - n / m)^2) ≤ n + δ * n^2 / m ↔
      (∑ v, h v * (h v - 1)) ≤ (1 + δ) * n^2 / m := by
  have heq : (∑ v, (h v - n / m)^2) =
      (∑ v, h v * (h v - 1)) + n - n^2 / m := by
    calc
      _ = ∑ v, (h v * (h v - 1) + h v * (1 - 2 * n / m) + (n / m)^2) :=
        sum_congr rfl fun v _ => by ring
      _ = _ := by
        rw [sum_add_distrib, sum_add_distrib, ← sum_mul, hs, sum_const,
          card_univ, nsmul_eq_mul, hcard]
        field_simp
        ring
  rw [heq, add_mul, one_mul, add_div]
  constructor <;> intro hle <;> linarith only [hle]

section Sampling

variable [Fintype ι]

/-- Conditional count after the other rows have been exposed. -/
noncomputable def count (n : ι → ℝ) (x : Ω → ι → ℝ) (ω : Ω) : ℝ :=
  ∑ i, n i * x ω i

theorem mean_count (p : Ω → ℝ) (n : ι → ℝ) (x : Ω → ι → ℝ) (r : ℝ)
    (hm : ∀ i, ∑ ω, p ω * x ω i = r) :
    ∑ ω, p ω * count n x ω = r * ∑ i, n i := by
  simp only [count, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← hm i, sum_mul]
  exact sum_congr rfl fun ω _ => by ring

/-- b is the joint inclusion probability of two different sites.
    The diagonal uses r even when many edges ask for the same site. -/
theorem square_count [DecidableEq ι] (p : Ω → ℝ) (n : ι → ℝ)
    (x : Ω → ι → ℝ) (r b : ℝ)
    (hp : ∀ i j, ∑ ω, p ω * (x ω i * x ω j) =
      b + (if i = j then r - b else 0)) :
    ∑ ω, p ω * (count n x ω)^2 =
      b * (∑ i, n i)^2 + (r - b) * ∑ i, (n i)^2 := by
  calc
    _ = ∑ i, ∑ j, n i * n j * (b + (if i = j then r - b else 0)) := by
      simp only [count, pow_two, sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← hp i j, mul_sum]
      exact sum_congr rfl fun ω _ => by ring
    _ = _ := by
      simp only [mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq,
        mem_univ, if_true, pow_two, sum_mul, mul_sum]
      congr 1
      · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
      · exact sum_congr rfl fun i _ => by ring

theorem factorial_split [DecidableEq ι] (p : Ω → ℝ) (n : ι → ℝ)
    (x : Ω → ι → ℝ) (r b : ℝ)
    (hm : ∀ i, ∑ ω, p ω * x ω i = r)
    (hp : ∀ i j, ∑ ω, p ω * (x ω i * x ω j) =
      b + (if i = j then r - b else 0)) :
    ∑ ω, p ω * (count n x ω * (count n x ω - 1)) =
      b * ((∑ i, n i) * ((∑ i, n i) - 1)) +
      (r - b) * ∑ i, n i * (n i - 1) := by
  have hh (y : ℝ) : y * (y - 1) = y^2 - y := by ring
  simp only [hh, mul_sub, sum_sub_distrib, mean_count p n x r hm,
    square_count p n x r b hp]
  ring

end Sampling

/-- Average the conditional factorial split over outside outcomes.
    hs records the raw second moment of the random conditional mean. -/
theorem average_split (p N C F : Ω → ℝ) (r γ M V : ℝ)
    (hm : ∑ ω, p ω * (r * N ω) = M)
    (hs : ∑ ω, p ω * (r * N ω)^2 = M^2 + V)
    (hf : ∀ ω, F ω = r^2 * (1 - γ) * (N ω * (N ω - 1)) +
      (r - r^2 * (1 - γ)) * C ω) :
    (∑ ω, p ω * F ω) = (1 - γ) * (M^2 + V - r * M) +
      (r - r^2 * (1 - γ)) * (∑ ω, p ω * C ω) := by
  rw [← hs, ← hm]
  simp only [mul_sub, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun ω _ => by rw [hf ω]; ring

/-- e is the reciprocal row size. C is now the expected collision count. -/
theorem variance_collisions (M V C r γ e δ : ℝ)
    (hm : 0 ≤ M) (hv : 0 ≤ V) (hc : 0 ≤ C)
    (hr : 0 ≤ r) (hr' : r ≤ 1/2) (hg : 0 ≤ γ) (hge : γ ≤ e) (he : e ≤ 1/2)
    (h : (1 - γ) * (M^2 + V - r*M) + (r - r^2 * (1 - γ)) * C ≤
          (1 + δ) * M^2) :
    V + r*C ≤ 2 * (r*M + (δ + e)*M^2) := by
  have h₁ := mul_nonneg (sub_nonneg.mpr hge) (sq_nonneg M)
  have h₂ := mul_nonneg (sub_nonneg.mpr (hge.trans he)) hv
  have h₃ := mul_nonneg (sub_nonneg.mpr hr') (mul_nonneg hr hc)
  have h₄ := mul_nonneg hg (mul_nonneg hr hm)
  have h₅ := mul_nonneg hg (mul_nonneg (sq_nonneg r) hc)
  linarith only [h, h₁, h₂, h₃, h₄, h₅]

/-- The last deterministic inequality after summing the coupling
    and mixture errors in the one-row theorem. -/
theorem error_eleven (M V C r γ e δ : ℝ)
    (hm : 0 ≤ M) (hv : 0 ≤ V) (hc : 0 ≤ C)
    (hr : 0 ≤ r) (hr' : r ≤ 1/2) (hg : 0 ≤ γ) (hge : γ ≤ e) (he : e ≤ 1/2)
    (hd : 0 ≤ δ)
    (h : (1 - γ) * (M^2 + V - r*M) + (r - r^2 * (1 - γ)) * C ≤
          (1 + δ) * M^2) :
    r*C + V + r*M + 4*e*(M^2 + V) ≤ 11 * (r*M + (δ + e)*M^2) := by
  have hb := variance_collisions M V C r γ e δ hm hv hc hr hr' hg hge he h
  linarith only [hb, mul_nonneg hr hm, mul_nonneg hr hc,
    mul_nonneg hd (sq_nonneg M), mul_nonneg (hg.trans hge) (sq_nonneg M),
    mul_nonneg (sub_nonneg.mpr he) hv]

section Fibres

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

noncomputable def multiplicity (f : Ω → κ) (v : κ) : ℝ :=
  ((univ.filter fun ω => f ω = v).card : ℝ)

theorem fibre_mass (f : Ω → κ) :
    ∑ v, multiplicity f v = (Fintype.card Ω : ℝ) := by
  simpa [multiplicity] using sum_fiberwise_of_maps_to
    (s := univ) (t := univ) (g := f) (fun i _ => mem_univ (f i)) (fun _ => (1 : ℝ))

theorem distinct_pairs [DecidableEq Ω] (f : Ω → κ) :
    (∑ i, ∑ j, (if i = j then (0 : ℝ) else 1) *
      (if f i = f j then (1 : ℝ) else 0)) =
    ∑ v, multiplicity f v * (multiplicity f v - 1) := by
  have hi (i : Ω) : (∑ j, (if i = j then (0 : ℝ) else 1) *
      (if f i = f j then (1 : ℝ) else 0)) = multiplicity f (f i) - 1 := by
    calc
      _ = ∑ j, ((if f j = f i then (1 : ℝ) else 0) -
                 (if i = j then (1 : ℝ) else 0)) := by
        refine sum_congr rfl fun j _ => ?_
        by_cases e : i = j
        · simp [e]
        · simp [e, eq_comm (a := f i)]
      _ = _ := by
        rw [sum_sub_distrib, sum_ite_eq, ← sum_filter]
        simp [multiplicity]
  simp_rw [hi]
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := f)
    (fun i _ => mem_univ (f i)) (fun i => multiplicity f (f i) - 1)]
  refine sum_congr rfl fun v _ => ?_
  calc
    _ = ∑ _i ∈ univ.filter (fun i => f i = v), (multiplicity f v - 1) := by
      exact sum_congr rfl fun i hi' => by rw [(mem_filter.mp hi').2]
    _ = _ := by simp [multiplicity, mul_sub]

theorem fibre_test [DecidableEq Ω] (f : Ω → κ) (m n δ : ℝ)
    (hm : m ≠ 0) (hk : (Fintype.card κ : ℝ) = m)
    (hn : (Fintype.card Ω : ℝ) = n) :
    (∑ v, (multiplicity f v - n / m)^2) ≤ n + δ * n^2 / m ↔
    (∑ i, ∑ j, (if i = j then (0 : ℝ) else 1) *
      (if f i = f j then (1 : ℝ) else 0)) ≤ (1 + δ) * n^2 / m := by
  rw [distinct_pairs]
  exact projection_variance n m δ _ hm hk ((fibre_mass f).trans hn)

end Fibres

section Criterion

variable {κ : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq ι]

def project (x : Ω → ι → κ) (s : Finset ι) (i : Ω) : ↥s → κ := fun a => x i a.val

omit [Fintype Ω] [Fintype κ] [DecidableEq ι] in
theorem agreement_indicator (x : Ω → ι → κ) (s : Finset ι) (i j : Ω) :
    (∏ a ∈ s, if x i a = x j a then (1 : ℝ) else 0) =
      if project x s i = project x s j then 1 else 0 := by
  by_cases he : project x s i = project x s j
  · rw [if_pos he]
    exact prod_eq_one fun a ha => if_pos (congrFun he ⟨a, ha⟩)
  · rw [if_neg he]
    have hh : ∃ a ∈ s, x i a ≠ x j a := by
      by_contra! hc
      exact he (funext fun a => hc a.val a.property)
    obtain ⟨a, ha, hne⟩ := hh
    exact prod_eq_zero ha (if_neg hne)

/-- A finite projection variance criterion for all nonnegative affine
    agreement factors. Indices may even label repeated transversals. -/
theorem projection_criterion [DecidableEq Ω] (rows : Finset ι)
    (x : Ω → ι → κ) (q n δ : ℝ)
    (hq : q ≠ 0) (hk : (Fintype.card κ : ℝ) = q)
    (hn : (Fintype.card Ω : ℝ) = n) :
    (∀ s ⊆ rows, (∑ v, (multiplicity (project x s) v - n / q^s.card)^2) ≤
      n + δ * n^2 / q^s.card) ↔
    (∀ u b : ι → ℝ, (∀ a, 0 ≤ u a) → (∀ a, 0 ≤ b a) →
      (∑ ij : Ω × Ω, (if ij.1 = ij.2 then (0 : ℝ) else 1) *
        ∏ a ∈ rows, (u a * (if x ij.1 a = x ij.2 a then 1 else 0) + b a)) ≤
        (1 + δ) * n^2 * ∏ a ∈ rows, (u a * q⁻¹ + b a)) := by
  rw [← agreement_iff rows (fun ij : Ω × Ω => if ij.1 = ij.2 then 0 else 1)
    (fun ij a => if x ij.1 a = x ij.2 a then 1 else 0)
    (fun _ => q⁻¹) ((1 + δ) * n^2)]
  refine forall_congr' fun s => forall_congr' fun _ => ?_
  have hm : (Fintype.card (↥s → κ) : ℝ) = q^s.card := by
    rw [Fintype.card_fun, Fintype.card_coe, Nat.cast_pow, hk]
  rw [fibre_test (project x s) _ _ δ (pow_ne_zero _ hq) hm hn,
      Fintype.sum_prod_type]
  simp only [agreement_indicator, prod_const, inv_pow, div_eq_mul_inv]


/-- Factors for sampling l out of q sites, normalized by (l/q)^2. -/
noncomputable def sameBonus (q l : ℝ) : ℝ := (q - l) / (q - 1) * (q / l)
noncomputable def base (q l : ℝ) : ℝ := (l - 1) / (q - 1) * (q / l)

theorem normalized (q l : ℝ) (hq : 1 < q) (hl : 1 ≤ l) :
    sameBonus q l * q⁻¹ + base q l = 1 := by
  have hq0 : q ≠ 0 := by linarith
  have hl0 : l ≠ 0 := by linarith
  have hq1 : q - 1 ≠ 0 := by linarith
  unfold sameBonus base
  field_simp
  ring

omit [DecidableEq ι] in
theorem row_endpoints (Q : ℕ) (hq : 1 < (Q : ℝ)) (P : Prop) [Decidable P] (y : ℝ) :
    sameBonus Q ((if P then 1 else Q : ℕ) : ℝ) * y +
      base Q ((if P then 1 else Q : ℕ) : ℝ) = if P then Q * y else 1 := by
  have hq0 : (Q : ℝ) ≠ 0 := by linarith
  have hq1 : (Q : ℝ) - 1 ≠ 0 := by linarith
  by_cases hp : P <;> simp [hp, sameBonus, base, hq1, hq0]

/-- The concrete integer row sizes in the projection criterion.
    The right side is the normalized distinct-pair sum, before dividing
    by the number of ordered pairs with replacement. -/
theorem fixed_rows_iff [DecidableEq Ω] (rows : Finset ι)
    (x : Ω → ι → κ) (Q : ℕ) (n δ : ℝ)
    (hq : 1 < (Q : ℝ)) (hk : Fintype.card κ = Q)
    (hn : (Fintype.card Ω : ℝ) = n) :
    (∀ s ⊆ rows, (∑ v, (multiplicity (project x s) v - n / (Q : ℝ)^s.card)^2) ≤
      n + δ * n^2 / (Q : ℝ)^s.card) ↔
    (∀ l : ι → ℕ, (∀ a, 1 ≤ l a) → (∀ a, l a ≤ Q) →
      (∑ ij : Ω × Ω, (if ij.1 = ij.2 then (0 : ℝ) else 1) *
        ∏ a ∈ rows, (sameBonus Q (l a) * (if x ij.1 a = x ij.2 a then 1 else 0) +
          base Q (l a))) ≤ (1 + δ) * n^2) := by
  have hq0 : 0 < (Q : ℝ) := by linarith
  have hq1 : 0 < (Q : ℝ) - 1 := by linarith
  have hnq : 1 ≤ Q := by exact_mod_cast hq.le
  constructor
  · intro ht l hl hu
    have hl' (a : ι) : 1 ≤ (l a : ℝ) := by exact_mod_cast hl a
    have hu' (a : ι) : (l a : ℝ) ≤ Q := by exact_mod_cast hu a
    have lp (a : ι) : 0 < (l a : ℝ) := lt_of_lt_of_le zero_lt_one (hl' a)
    have h := (projection_criterion rows x Q n δ hq0.ne' (by rw [hk]) hn).mp ht
      (fun i => sameBonus Q (l i)) (fun i => base Q (l i))
      (fun i => mul_nonneg (div_nonneg (sub_nonneg.mpr (hu' i)) hq1.le)
        (div_nonneg hq0.le (lp i).le))
      (fun i => mul_nonneg (div_nonneg (sub_nonneg.mpr (hl' i)) hq1.le)
        (div_nonneg hq0.le (lp i).le))
    have hh (a : ι) := normalized Q (l a) hq (hl' a)
    simpa only [hh, prod_const_one, mul_one] using h
  · intro ht s hs
    have h := ht (fun a => if a ∈ s then 1 else Q)
      (by intro a; by_cases ha : a ∈ s <;> simp [ha, hnq])
      (by intro a; by_cases ha : a ∈ s <;> simp [ha, hnq])
    have hm : (Fintype.card (↥s → κ) : ℝ) = (Q : ℝ)^s.card := by
      rw [Fintype.card_fun, Fintype.card_coe, Nat.cast_pow, hk]
    have hf : rows.filter (fun a => a ∈ s) = s := by
      ext a
      exact mem_filter.trans (and_iff_right_of_imp fun ha => hs ha)
    rw [fibre_test (project x s) _ _ δ (pow_ne_zero _ hq0.ne') hm hn,
      le_div_iff₀ (pow_pos hq0 _)]
    rw [Fintype.sum_prod_type] at h
    simp only [row_endpoints Q hq, ← prod_filter, hf, prod_mul_distrib,
      prod_const, agreement_indicator] at h
    simp only [sum_mul]
    refine le_trans (le_of_eq ?_) h
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

end Criterion

end TransversalRows
