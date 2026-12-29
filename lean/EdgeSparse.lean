import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Dimension estimates from separated coordinate cuts, Section 8.6. -/
namespace Conditioning.EdgeSparse
noncomputable section
variable {ι : Type*}

/-- Diameter at most D in the maximum norm. -/
def Narrow (S : Set (ι → ℝ)) (D : ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ i, x i - y i ≤ D

def Between (q a b : ℝ) : Prop := (a < q ∧ q < b) ∨ (b < q ∧ q < a)

def Cuts (F : Set (ι → ℝ)) (K D : ℝ) : Prop :=
  ∃ Q : ι → Set ℝ,
    (∀ i, ∀ q ∈ Q i, ∀ r ∈ Q i, q < r → D < r-q) ∧
    ∀ x ∈ F, ∀ y ∈ F, (∀ i, x i - y i ≤ D) → (∀ i, y i - x i ≤ D) →
      (∃ i, D/K < x i - y i) → ∃ j, ∃ q ∈ Q j, Between q (x j) (y j)

open Classical in
def tag (S : Set (ι → ℝ)) (Q : ι → Set ℝ) (x : ι → ℝ) (i : ι) : Bool :=
  decide (∃ q ∈ Q i, x i < q ∧ ∃ y ∈ S, q < y i)

variable {S F : Set (ι → ℝ)} {K D : ℝ}

theorem split_tag {Q : ι → Set ℝ}
    (sep : ∀ i, ∀ q ∈ Q i, ∀ r ∈ Q i, q < r → D < r-q)
    (hs : Narrow S D) {x y : ι → ℝ} (hx : x ∈ S) (hy : y ∈ S)
    {i : ι} {q : ℝ} (hq : q ∈ Q i) (h₁ : x i < q) (h₂ : q < y i) :
    tag S Q x ≠ tag S Q y := by
  classical
  intro e
  have tx : tag S Q x i = true := by
    unfold tag
    exact decide_eq_true ⟨q,hq,h₁,y,hy,h₂⟩
  rw [e] at tx
  unfold tag at tx
  obtain ⟨r,hr,hyr,z,hz,hrz⟩ := of_decide_eq_true tx
  linarith [sep i q hq r hr (h₂.trans hyr), hs z hz x hx i]

theorem partition (hc : Cuts F K D) (sub : S ⊆ F) (hs : Narrow S D) :
    ∃ f : (ι → ℝ) → (ι → Bool), ∀ b, Narrow {x ∈ S | f x = b} (D/K) := by
  obtain ⟨Q,sep,cross⟩ := hc
  refine ⟨tag S Q, ?_⟩
  rintro b x ⟨hx,ex⟩ y ⟨hy,ey⟩ i
  by_contra! h
  obtain ⟨j,q,hq,hb⟩ := cross x (sub hx) y (sub hy) (hs x hx y hy)
    (hs y hy x hx) ⟨i,h⟩
  rcases hb with hxy|hyx
  · exact split_tag sep hs hx hy hq hxy.1 hxy.2 (ex.trans ey.symm)
  · exact split_tag sep hs hy hx hq hyx.1 hyx.2 (ey.trans ex.symm)

/-- Coding the cover after n cuts. No finiteness is assumed on the point set. -/
theorem cover (n : ℕ) (hc : ∀ j : ℕ, j < n → Cuts F K (D / K^j))
    (sub : S ⊆ F) (hs : Narrow S D) :
    ∃ f : (ι → ℝ) → Fin n → ι → Bool,
      ∀ b, Narrow {x ∈ S | f x = b} (D / K^n) := by
  classical
  induction n generalizing D S with
  | zero =>
    refine ⟨fun _ _ _ => false, ?_⟩
    rintro b x ⟨hx,_⟩ y ⟨hy,_⟩ i
    simpa using hs x hx y hy i
  | succ n ih =>
    have h₀ : Cuts F K D := by simpa using hc 0 (Nat.zero_lt_succ n)
    obtain ⟨f,hf⟩ := partition h₀ sub hs
    have rest : ∀ j : ℕ, j < n → Cuts F K (D / K / K^j) := by
      intro j hj
      rw [div_div, show K * K^j = K^(j+1) from (pow_succ' K j).symm]
      exact hc (j+1) (Nat.succ_lt_succ hj)
    have next : ∀ b : ι → Bool, ∃ g : (ι → ℝ) → Fin n → ι → Bool,
        ∀ d, Narrow {x ∈ {x ∈ S | f x = b} | g x = d} (D / K / K^n) :=
      fun b => ih rest (fun _ hx => sub hx.1) (hf b)
    choose g hg using next
    refine ⟨fun x => Fin.cons (f x) (g (f x) x), ?_⟩
    intro b
    have member : ∀ x ∈ {x ∈ S | Fin.cons (f x) (g (f x) x) = b},
        x ∈ {x ∈ {x ∈ S | f x = b 0} | g (b 0) x = fun i => b i.succ} := by
      rintro x ⟨hx,he⟩
      have he₀ : f x = b 0 := by simpa using congrFun he 0
      refine ⟨⟨hx,he₀⟩, ?_⟩
      rw [← he₀]
      funext i
      simpa using congrFun he i.succ
    intro x hx y hy i
    rw [pow_succ', ← div_div]
    exact hg (b 0) (fun j => b j.succ) x (member x hx) y (member y hy) i

theorem number_codes [DecidableEq ι] [Fintype ι] (n : ℕ) :
    Fintype.card (Fin n → ι → Bool) = (2 ^ Fintype.card ι)^n := by
  simp [Fintype.card_fun]

/-- Every packing finer than the final scale injects into the cover codes. -/
theorem packing [Fintype ι] (n : ℕ) (hc : ∀ j : ℕ, j < n → Cuts F K (D / K^j))
    (sub : S ⊆ F) (hs : Narrow S D) {α : Type*} [Fintype α]
    (p : α → ι → ℝ) (hp : ∀ a, p a ∈ S)
    (sep : ∀ a b, a ≠ b → ∃ i, D / K^n < p a i - p b i ∨ D / K^n < p b i - p a i) :
    Fintype.card α ≤ (2 ^ Fintype.card ι)^n := by
  classical
  obtain ⟨f,hf⟩ := cover n hc sub hs
  have inj : Function.Injective (fun a => f (p a)) := by
    intro a b hab
    by_contra h
    obtain ⟨i,hi⟩ := sep a b h
    rcases hi with h₁|h₂
    · exact (not_lt_of_ge (hf (f (p b)) _ ⟨hp a,hab⟩ _ ⟨hp b,rfl⟩ i)) h₁
    · exact (not_lt_of_ge (hf (f (p b)) _ ⟨hp b,rfl⟩ _ ⟨hp a,hab⟩ i)) h₂
  rw [← number_codes (ι := ι) n]
  exact Fintype.card_le_of_injective _ inj

/-- Integer determinant separation for two fractions, with positive denominators. -/
theorem determinant (p q : ℤ) (b d : ℕ) (hb : 0 < (b : ℝ)) (hd : 0 < (d : ℝ))
    (hlt : (p : ℝ) / b < (q : ℝ) / d) :
    1 ≤ ((q : ℝ) / d - (p : ℝ) / b) * b * d := by
  have hh : p * (d : ℤ) < q * (b : ℤ) := by
    exact_mod_cast (div_lt_div_iff₀ hb hd).mp hlt
  have hi : 1 ≤ q * (b : ℤ) - p * (d : ℤ) := by omega
  have hr : (1 : ℝ) ≤ (q : ℝ) * b - (p : ℝ) * d := by exact_mod_cast hi
  convert hr using 1
  field_simp
  ring

def SmallDen (D : ℝ) : Set ℝ :=
  {x | ∃ p : ℤ, ∃ b : ℕ, 0 < (b : ℝ) ∧ D * (b : ℝ)^2 < 1 ∧ x = (p : ℝ)/b}

theorem separated (hD : 0 < D) {x y : ℝ}
    (hx : x ∈ SmallDen D) (hy : y ∈ SmallDen D) (hlt : x < y) : D < y - x := by
  obtain ⟨p,b,hb,h₁,rfl⟩ := hx
  obtain ⟨q,d,hd,h₂,rfl⟩ := hy
  have h₃ : D * b * d < 1 := by
    nlinarith [mul_nonneg hD.le (sq_nonneg ((b : ℝ) - d))]
  exact lt_of_mul_lt_mul_right
    (lt_of_mul_lt_mul_right (h₃.trans_le (determinant p q b d hb hd hlt)) hd.le) hb.le

/-- A witness at inverse squared denominator at least h L forces a surviving cut. -/
theorem retain {h L b : ℝ} (hK : 0 < K) (hD : 0 < D)
    (hs : D/K < h) (hk : K < L) (hb : 0 < b) (bound : h * L * b^2 ≤ 1) :
    D * b^2 < 1 := by
  have hh := (div_lt_iff₀ hK).mp hs
  have ht : 0 < h := (div_pos hD hK).trans hs
  exact (mul_lt_mul_of_pos_right (hh.trans (mul_lt_mul_of_pos_left hk ht))
    (sq_pos_of_pos hb)).trans_le bound

/-- Two different witnesses inside one coordinate hull force a smaller next use. -/
theorem reuse {a D h t L : ℝ} (hD : 0 < D) (ha : 0 < a) (hl : 0 < L)
    (ht : 0 ≤ t) (hh : D/2 ≤ h)
    (hdet : a^2 * h * t * L^2 ≤ D^2) : t ≤ 2*D/(a^2 * L^2) := by
  apply (le_div_iff₀ (by positivity : 0 < a^2 * L^2)).mpr
  apply le_of_mul_le_mul_left _ hD
  have m := mul_le_mul_of_nonneg_right hh (show 0 ≤ a^2*t*L^2 by positivity)
  nlinarith

/-- A pair separated in any coordinate straddles some fraction. The witness
coordinate can differ from the coordinate measuring the separation. -/
def Witnesses (F : Set (ι → ℝ)) (L R : ℝ) : Prop :=
  ∀ x ∈ F, ∀ y ∈ F, (∀ i, x i - y i ≤ R) → (∀ i, y i - x i ≤ R) →
    ∀ i, 0 < x i - y i → ∃ j, ∃ p : ℤ, ∃ b : ℕ, 0 < (b : ℝ) ∧
      (x i - y i) * L * (b : ℝ)^2 ≤ 1 ∧ Between ((p : ℝ)/b) (x j) (y j)

theorem witness_cut {L R : ℝ} (h : Witnesses F L R)
    (hk : 0 < K) (hL : K < L) (hD : 0 < D) (hR : D ≤ R) : Cuts F K D := by
  refine ⟨fun _ => SmallDen D, fun _ _ hx _ hy hlt => separated hD hx hy hlt, ?_⟩
  rintro x hx y hy hxy hyx ⟨i,hi⟩
  obtain ⟨j,p,b,hb,hm,hq⟩ := h x hx y hy (fun t => (hxy t).trans hR)
    (fun t => (hyx t).trans hR) i ((div_pos hD hk).trans hi)
  exact ⟨j,_,⟨p,b,hb,retain hk hD hi hL hb hm,rfl⟩,hq⟩

theorem witness_scales {L R : ℝ} (h : Witnesses F L R)
    (hk : 1 < K) (hL : K < L) (hD : 0 < D) (hR : D ≤ R) (j : ℕ) :
    Cuts F K (D / K^j) := by
  have hk' := lt_trans zero_lt_one hk
  exact witness_cut h hk' hL (div_pos hD (pow_pos hk' j))
    ((div_le_self hD.le (one_le_pow₀ hk.le)).trans hR)

/-- Packing estimate directly from the rational crossing hypothesis. -/
theorem rational_packing [Fintype ι] {L R : ℝ} (h : Witnesses F L R)
    (hk : 1 < K) (hL : K < L) (hD : 0 < D) (hR : D ≤ R)
    (n : ℕ) (sub : S ⊆ F) (hs : Narrow S D) {α : Type*} [Fintype α]
    (p : α → ι → ℝ) (hp : ∀ a, p a ∈ S)
    (sep : ∀ a b, a ≠ b → ∃ i, D / K^n < p a i - p b i ∨ D / K^n < p b i - p a i) :
    Fintype.card α ≤ (2 ^ Fintype.card ι)^n :=
  packing n (fun j _ => witness_scales h hk hL hD hR j) sub hs p hp sep

/-- At the first successful scale, the number of words is at most the
dimension factor times the desired power of the scale ratio. -/
theorem power_bound {B K R r η : ℝ} (hk : 1 < K) (hb : 0 ≤ B)
    (hη : 0 ≤ η) (he : B ≤ K ^ η) (hr : 0 < r)
    (n : ℕ) (hprev : r ≤ R / K^n) : B^(n+1) ≤ B * (R/r)^η := by
  have hk' := lt_trans zero_lt_one hk
  have hrat : K^n ≤ R/r := (le_div_iff₀ hr).mpr (by
    rw [mul_comm]
    exact (le_div_iff₀ (pow_pos hk' n)).mp hprev)
  rw [pow_succ']
  apply mul_le_mul_of_nonneg_left _ hb
  calc
    B^n ≤ (K^η)^n := pow_le_pow_left₀ hb he n
    _ = (K^n)^η := by rw [← Real.rpow_mul_natCast hk'.le, mul_comm, Real.rpow_natCast_mul hk'.le]
    _ ≤ (R/r)^η := Real.rpow_le_rpow (pow_pos hk' n).le hrat hη

/-- A quantitative local packing form of zero Assouad dimension. The packing
constant is independent of η. Only the starting scale depends on η. -/
theorem local_packing [Fintype ι]
    (h : ∀ L : ℝ, 0 < L → ∃ R : ℝ, 0 < R ∧ Witnesses F L R)
    (η : ℝ) (hη : 0 < η) :
    ∃ R : ℝ, 0 < R ∧ ∀ D r : ℝ, 0 < r → r ≤ D → D ≤ R →
      ∀ S ⊆ F, Narrow S D → ∀ (α : Type) [Fintype α] (p : α → ι → ℝ),
        (∀ a, p a ∈ S) →
        (∀ a b, a ≠ b → ∃ i, r < p a i - p b i ∨ r < p b i - p a i) →
        (Fintype.card α : ℝ) ≤ (2:ℝ)^Fintype.card ι * (D/r)^η := by
  let B := (2:ℝ)^Fintype.card ι
  have hb : 0 < B := by unfold B; positivity
  let K := (B+1)^η⁻¹
  have hk : 1 < K := Real.one_lt_rpow (by linarith : 1 < B+1) (inv_pos.mpr hη)
  have hk' : 0 < K := zero_lt_one.trans hk
  have he : B ≤ K^η := by
    unfold K
    rw [← Real.rpow_mul (by linarith : 0 ≤ B+1), inv_mul_cancel₀ hη.ne', Real.rpow_one]
    linarith
  obtain ⟨R,hR,hw⟩ := h (K+1) (by linarith)
  refine ⟨R,hR,?_⟩
  intro D r hr hrd hdr S sub hs α inst p hp sep
  obtain ⟨n,hle,hlt⟩ := exists_nat_pow_near ((one_le_div hr).mpr hrd) hk
  have prev : r ≤ D / K^n := by
    rw [le_div_iff₀ (pow_pos hk' n), mul_comm]
    exact (le_div_iff₀ hr).mp hle
  have small : D / K^(n+1) < r := by
    rw [div_lt_iff₀ (pow_pos hk' _), mul_comm]
    exact (div_lt_iff₀ hr).mp hlt
  have bound := rational_packing hw hk (by linarith) (hr.trans_le hrd) hdr
    (n+1) sub hs p hp (by
      intro a b hab
      obtain ⟨i,hi⟩ := sep a b hab
      exact ⟨i,hi.imp (lt_trans small) (lt_trans small)⟩)
  apply le_trans _ (power_bound hk hb.le hη.le he hr n prev)
  unfold B
  exact_mod_cast bound

end
end Conditioning.EdgeSparse
