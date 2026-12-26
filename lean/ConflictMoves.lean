import ConflictLoad
import ResetMoments

/-! Finite displacement bounds using the square load and the actual unweighted loss. -/
namespace Conditioning.Bridges
open Finset Real Decouple Stein Slices
noncomputable section
open scoped Classical
variable {α : Type*} [DecidableEq α] [Fintype α] {m K J B k S : ℕ}
variable {p a b c d t R δ A : ℝ}
variable (H : Finset (Finset α)) (r : Finset α → ℕ)
variable (w : Score α)
variable {U : List (Finset α)} {F : Finset α} {f : ℕ → List ℕ → ℝ}

variable {W : ℝ}

theorem load_cut (s T : Finset α) (hs : T ⊆ s) (hd : 0 < d) :
    (∑ y ∈ T, conflictLoad H w s y) ≤ T.card * d + loadEnergy H w s / d := by
  have he : (∑ y ∈ T, conflictLoad H w s y ^ 2) ≤ loadEnergy H w s :=
    sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)
  refine le_trans ?_ (add_le_add le_rfl (div_le_div_of_nonneg_right he hd.le))
  rw [← nsmul_eq_mul,← sum_const,div_eq_mul_inv,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  rw [← div_eq_mul_inv,← sub_le_iff_le_add',le_div_iff₀ hd]
  nlinarith [sq_nonneg (conflictLoad H w s y - d)]

theorem load_slice (h' : Central α p (m+1))
    (hW : 0 < W) (hw : slice univ m (loadEnergy H w) ≤ W)
    (f g : Finset α → ℝ) {z x : ℝ} (hz : 0 < z)
    (hx : slice univ m g ≤ x) (hc : 4*(rate α m)^2*x*W ≤ z^2)
    (hf : ∀ s, ∃ T ⊆ s, (T.card:ℝ) = g s ∧ f s ≤ ∑ y ∈ T, conflictLoad H w s y) :
    rate α m * slice univ m f ≤ z := by
  have hm : 0 < Fintype.card α - m := Nat.sub_pos_of_lt h'.valid
  have hq : 0 < rate α m := by rw [rate]; positivity
  obtain ⟨d,hd,he⟩ := balance_terms hq hW hz hc
  apply le_trans _ he
  apply mul_le_mul_of_nonneg_left _ hq.le
  have h (s) : f s ≤ d*g s + d⁻¹*loadEnergy H w s := by
    obtain ⟨T,hs,ht,hf'⟩ := hf s
    have hh := load_cut H w s T hs hd
    rw [ht,mul_comm (g s),div_eq_inv_mul] at hh
    exact hf'.trans hh
  refine (level_mono (m := m) (fun s _ => h s)).trans ?_
  rw [level_add,level_scale,level_scale,mul_comm x,div_eq_inv_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hx hd.le)
    (mul_le_mul_of_nonneg_left hw (by positivity))

def actualLoss (m : ℕ) (p : ℝ) :=
  2048 * (freeWeight H univ).total p + rate α m * slice univ m (damage H (white α))

variable {ι X : Type*} {A : Action ι X} {z : ι} {I : List ι}
variable (view : ℕ → Finset α → X)

theorem load_ordinary (hd : Display view A z I)
    (h' : Central α p (m+1))
    (hr : Monotone r) (hu : UnitRank r) (hrd : Deletion (height r))
    (hb : 1024 * avg p univ (height r) ≤ ((m:ℝ)+1)*b)
    (hc : actualLoss H m p ≤ ((m:ℝ)+1)*c) :
    Ordinary A (law (observe H r view) (m+1)) (law (observe H r view) m) z I b c := by
  intro f V W hv hw hz hi
  let g := fun s => f (observe H r view s)
  let gain := fun s x => (freeWeight H univ).val x (insert x s)
  let loss := fun s x => (white α).val x (insert x s) * ((removed H s x).card:ℝ)
  have hm : m < Fintype.card α := h'.valid
  have he (s : Finset α) (x : α) (_ : x ∉ s) :
      |g (insert x s) - g s| ≤ V * (height r (insert x s) - height r s) +
        W * (gain s x + loss s x) := by
    have hh := step_cost H r view hd hz hw hi s x (k := r s)
      ((hu s x).imp_right Or.inl)
    have hle : height r s ≤ height r (insert x s) := Nat.cast_le.mpr (hr (subset_insert ..))
    rw [show (r s:ℝ) = height r s from rfl,abs_of_nonneg (sub_nonneg.mpr hle)] at hh
    simpa only [g,observe,gain,loss,white,one_mul] using hh
  have hh := flow_le he m
  rw [white_flux hm,abs_mul,abs_of_pos (by positivity : (0:ℝ) < m+1),
    flow_add,flow_scale,flow_scale,flow_add] at hh
  have h₁ := (flow_rank r hrd hr h').trans hb
  have h₂ : flow m gain + flow m loss ≤ ((m:ℝ)+1)*c := by
    refine le_trans ?_ hc
    rw [actualLoss]
    exact add_le_add (flow_free H hm h') (flow_damage H m (white α)).le
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < m+1 by positivity)
  exact hh.trans ((add_le_add (mul_le_mul_of_nonneg_left h₁ hv)
    (mul_le_mul_of_nonneg_left h₂ hw)).trans_eq (by ring))


theorem load_auxiliary (hd : Display view A z I) (hr : RankOf H r)
    (hl : ∀ x, Legal H {x}) (he : ExtendsFree H w)
    (h : Central α p m) (h' : Central α p (m+1)) (hW : 0 < W)
    (hw : slice univ m (loadEnergy H w) ≤ W)
    (hb : 0 < gap H w p * b) (hc : 0 < gap H w p * c)
    (hf : 4*(rate α m)^2*(1024*avg p univ (height r))*W ≤ (gap H w p * b)^2)
    (hi : 4*(rate α m)^2*(2048*hMean H univ p)*W ≤ (gap H w p * c)^2) :
    FluxBound (observe H r view) w (freeWeight H univ) A z I m p b c := by
  have h₁ : rate α m * slice univ m (failure r w) ≤ gap H w p * b := by
    apply load_slice H w h' hW hw _ (height r) hb _ hf
    · intro s
      obtain ⟨T,hs,ht,hh⟩ := charge_failure H r w hr hl s
      exact ⟨T,hs,by rw [height,ht],hh⟩
    exact up_slice h (fun _ => Nat.cast_nonneg _) (fun _ _ hs => Nat.cast_le.mpr (rank_mono H r hr hs))
  have h₂ := load_slice H w h' hW hw (damage H w) _ hc
    (incoming_slice (freeWeight H univ) h) hi
    (fun s => ⟨iso H s,sdiff_subset,(all_in H s).symm,charge_damage H w s⟩)
  intro f U V hu hv hz hi'
  have hh := flow_le (auxiliary_step H r view w hd (rank_unit H r hr) he hu hv hz hi') m
  rw [flow_add,flow_scale,flow_scale] at hh
  exact hh.trans ((add_le_add (mul_le_mul_of_nonneg_left h₁ hu)
    (mul_le_mul_of_nonneg_left h₂ hv)).trans_eq (by unfold gap; ring))

end
end Conditioning.Bridges
