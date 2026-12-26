import SliceFlux

/-! Finite conditional comparison for an observed uniform sample. The parameter m is
the size before insertion. No lower bound on ratios of different means is assumed. -/
namespace Conditioning.Bridges
open Finset Real Decouple Stein Slices
noncomputable section
variable {α : Type*} [DecidableEq α] [Fintype α] {p : ℝ}
variable {m : ℕ} {ι X : Type*} {A : Action ι X} {i z : ι}
variable (obs : Finset α → X)

structure Channel (A : Action ι X) (z i : ι) (m : ℕ) (p d e : ℝ) where
  count : Coordinate A i
  score : Score α
  positive : 0 < score.total p
  readout : Counts obs score count
  free : ExactStep obs score (fun x => A.go i 1 (A.go z 1 x))
  source : sourceCost score m p ≤ score.total p * d
  target : targetCost score m p ≤ score.total p * e

structure Moves (A : Action ι X) (z : ι) (I : List ι) (m : ℕ) (p a b c : ℝ) where
  start : Central α p m
  finish : Central α p (m+1)
  upper : Score α
  lower : Score α
  gap : lower.total p < upper.total p
  budget : linkCost upper lower m p ≤ (upper.total p - lower.total p)*a
  shift : FluxBound obs upper lower A z I m p b c
  ordinary : Ordinary A (law obs (m+1)) (law obs m) z I b c

variable {obs} {I : List ι} {a b c d e : ℝ}
variable (r : Moves obs A z I m p a b c)

include r in
theorem moves_link :
    Link A (law obs (m+1)) (law obs m) z I a b c :=
  score_link obs r.upper r.lower r.start r.finish r.gap r.budget r.shift

include r in
theorem moves_balance (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (channels : ∀ j ∈ I, Channel obs A z j m p d e) :
    Balance A (law obs (m+1)) z I (a+d+e) (2*b) (2*c) := by
  refine link_balance (moves_link r) r.ordinary hb hc hd he ?_
  intro j hj
  let u := channels j hj
  exact ⟨u.count,u.score.total p,u.positive,
    free_input obs u.score u.count r.start r.finish.valid u.readout u.free u.source,
    centered_input obs u.score u.count r.start r.finish u.readout u.target⟩

include r in
theorem moves_equation (u : Channel obs A z i m p d e) :
    Equation u.count (law obs (m+1)) (z::I) (u.score.total p)
      (u.score.total p * (a+d)) (u.score.total p * (b+c)) :=
  link_equation (moves_link r) u.count u.positive
    (free_input obs u.score u.count r.start r.finish.valid u.readout u.free u.source)

include r in
theorem slice_direct (u : Channel obs A z i m p d e)
    {f : X → ℝ} (hf : Bounded f 1) :
    let ν := u.score.total p
    |law obs (m+1) f - law obs (m+1) (replaceAt u.count ν f)| ≤
      ν*(a+d)*(6/√ν) + ν*(b+c)*(2*(6/√ν)) :=
  direct u.count u.positive (moves_equation r u) hf

include r in
theorem slice_poisson (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (channels : ∀ j ∈ I, Channel obs A z j m p d e)
    (hi : i ∈ I) {t B : ℕ} (ht : 0 < t) (hB : 0 < B) (k : ℕ) (hk : t ≤ B^k)
    {f : X → ℝ} (hf : Bounded f 1) :
    let u := channels i hi
    let ν := u.score.total p
    |law obs (m+1) f - law obs (m+1) (replaceAt u.count ν f)| ≤
      2*((I.length+1:ℝ)*(factor I.length k * ((a+d+e)*t+2*(2*b)+2*(2*c)*B))) +
      (ν*(a+d)*(6/√ν) + ν*(b+c)*(2*(6/√ν)/t) + (I.length+1:ℝ)*(t*(6/√ν))) := by
  let u := channels i hi
  exact box_poisson u.count (law_normal obs r.finish.valid) u.positive
    (moves_equation r u) (moves_balance r hb hc hd he channels)
    (by positivity) (by positivity) (by positivity) ht hB k hk hf

end
end Conditioning.Bridges
