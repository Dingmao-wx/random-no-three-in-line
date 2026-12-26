import RegionalPrice

/-! Convert scale-free moment bounds into the fixed-size insertion test. -/
namespace Conditioning.Bridges
open Filter Topology Finset Real Decouple Stein Slices
noncomputable section
open scoped Classical
variable {α : Type*} [DecidableEq α] [Fintype α] {m B k S : ℕ}
variable {p a b c δ A : ℝ}
variable {H : Finset (Finset α)} {r : Finset α → ℕ} {w : Score α}
variable {U : List (Finset α)} {F : Finset α} {f : ℕ → List ℕ → ℝ}

variable {C e D W : ℝ}

def loadScale (C e : ℝ) := 4096*C*e
def rankScale (D : ℝ) := 100000/√D

structure NormalizedLoad (H : Finset (Finset α)) (r : Finset α → ℕ) (w : Score α)
    (m B k : ℕ) (p W D C e : ℝ) : Prop where
  hp : 0 < p
  hu : p ≤ 1/2
  size : 16384 ≤ center α p
  level : m+1 = ⌊center α p⌋₊
  base : 0 < B
  width : center α p ≤ ((B:ℝ)^k)^2
  pos : 0 < e
  constant : 1 ≤ C
  round : 1+4098*p*center α p ≤ e*√(center α p)
  mass : 0 < hMean H univ p
  gain : hMean H univ p * D ≤ w.total p
  score : w.spread p ≤ w.total p * e^2
  region : ∀ F, (freeWeight H F).spread p ≤ hMean H F p * e^2
  witness : 0 < W
  energy : slice univ m (loadEnergy H w) ≤ W
  dispersion : (rate α m)^2*center α p*W ≤ C*(gap H w p)^2
  rank : avg p univ (height r) ≤ center α p * e^4
  sparse : (B:ℝ)^2*hMean H univ p ≤ center α p * e^4
  damage : B*actualLoss H m p ≤ center α p * e^2

theorem loadScale_lower (hC : 1 ≤ C) (he : 0 < e) : 4096*e ≤ loadScale C e :=
  mul_le_mul_of_nonneg_right (by linarith) he.le

theorem load_displacement {q T g z x u : ℝ} (hC : 1 ≤ C) (he : 0 < e)
    (hw : 0 < W) (hd : q^2*T*W ≤ C*g^2) (hz : 0 < z)
    (hu : 0 ≤ u) (hc : u ≤ 2048) (hx : z^2*x ≤ T*e^4) :
    4*q^2*(u*x)*W ≤ (g*(loadScale C e^2/z))^2 := by
  have h1 : C ≤ C^4 := le_self_pow₀ hC (by decide)
  have h2 : 4*u*C ≤ (4096*C)^4 := by
    have h0 : 0 ≤ C := by linarith
    rw [mul_pow]
    linarith only [h0,h1,mul_le_mul_of_nonneg_right hc h0]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < z^2)
  calc
    _ = 4*u*q^2*W*(z^2*x) := by ring
    _ ≤ 4*u*q^2*W*(T*e^4) := by gcongr
    _ = 4*u*e^4*(q^2*T*W) := by ring
    _ ≤ 4*u*e^4*(C*g^2) := by gcongr
    _ = 4*u*C*(g^2*e^4) := by ring
    _ ≤ (4096*C)^4*(g^2*e^4) := by gcongr
    _ = _ := by unfold loadScale; field_simp; ring

set_option maxHeartbeats 900000 in
theorem normalized_test (h : NormalizedLoad H r w m B k p W D C e)
    (hd : loadScale C e ≤ 1) (hD : 100000^2 ≤ D) :
    LoadTest H r w m B k p W D (rankScale D) (loadScale C e) := by
  have hC := h.constant
  have he := h.pos
  have hl := loadScale_lower hC he
  have hδ : 0 < loadScale C e := by linarith
  have hy : 0 < √D := Real.sqrt_pos.mpr (by linarith)
  have hz : 100000 ≤ √D := (Real.le_sqrt (by norm_num) (by linarith)).mpr hD
  have hT : center α p ≤ 2*((m:ℝ)+1) := by
    have ht := Nat.lt_floor_add_one (center α p)
    rw [← h.level] at ht
    push_cast at ht
    linarith [h.size]
  have hh : 2048*e^2 ≤ loadScale C e^2 := by
    have hv := pow_le_pow_left₀ (by positivity) hl 2
    nlinarith only [hv,sq_nonneg e]
  have hs : e^2 ≤ (loadScale C e/4096)^2 :=
    pow_le_pow_left₀ he.le (by linarith) 2
  have hB : 0 < (B:ℝ) := by exact_mod_cast h.base
  have hq : p ≤ 1 := by linarith [h.hu]
  refine ⟨h.hp,h.hu,h.size,h.level,h.base,h.width,hδ,hd,
    by unfold rankScale; positivity, (div_le_iff₀ hy).mpr (by simpa using hz),
    h.round.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)),
    by linarith, (div_mul_cancel₀ _ hy.ne').ge,h.mass,h.gain,
    h.score.trans (mul_le_mul_of_nonneg_left hs (total_pos _ h.hp.le hq)),
    fun F => (h.region F).trans (mul_le_mul_of_nonneg_left hs (total_pos _ h.hp.le hq)),
    h.witness,h.energy,?_,?_,?_,?_⟩
  · have he2 : e^4 ≤ e^2 := pow_le_pow_of_le_one he.le (by linarith) (by decide)
    calc
      _ ≤ 1024*(2*((m:ℝ)+1)*e^2) := by
        apply mul_le_mul_of_nonneg_left (h.rank.trans _) (by norm_num)
        gcongr
      _ = ((m:ℝ)+1)*(2048*e^2) := by ring
      _ ≤ _ := by gcongr
  · rw [← mul_div_assoc,le_div_iff₀ hB,mul_comm (actualLoss H m p)]
    refine h.damage.trans ?_
    calc
      _ ≤ 2*((m:ℝ)+1)*e^2 := by gcongr
      _ = ((m:ℝ)+1)*(2*e^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [sq_nonneg e]) (by positivity)
  · simpa only [div_one] using load_displacement (x := avg p univ (height r)) (u := 1024)
      hC he h.witness h.dispersion zero_lt_one (by norm_num) (by norm_num)
      (by simpa using h.rank)
  · exact load_displacement hC he h.witness h.dispersion hB (by norm_num) le_rfl h.sparse

end
end Conditioning.Bridges
