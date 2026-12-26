import RayCorrection

/-! Local isolation probability at the edge and in its boundary layer. -/
namespace Conditioning.Square
open Finset Real Filter Topology RandomGrid
noncomputable section

def edgeH (c y : ℝ) :=
  Real.exp (-(c^2)*(edgeD y + y*(1-y)) + raySeries c 0 y)

theorem edgeH_pos (c y : ℝ) : 0 < edgeH c y := Real.exp_pos _

variable {N : ℕ → ℕ} {c : ℕ → ℝ} {c₀ t y s d : ℝ}

theorem normalized_site_limit (hN : Tendsto N atTop atTop) (x : ∀ i, Point (N i))
    (ha : Tendsto (fun i => unitCoord (x i).1) atTop (𝓝 s))
    (hb : Tendsto (fun i => unitCoord (x i).2) atTop (𝓝 y))
    (hc : Tendsto c atTop (𝓝 c₀)) (hp : 0 < c₀)
    (hd : Tendsto (fun i => (siteDegree (x i):ℝ)/(N i:ℝ)^2 - (6/π^2)*log (N i:ℝ))
      atTop (𝓝 d)) :
    Tendsto (fun i => (N i:ℝ)^((6/π^2)*(c i)^2) * siteProduct (x i) (c i/N i))
      atTop (𝓝 (Real.exp (-(c₀^2)*d + raySeries c₀ s y))) := by
  have h := (ray_series_limit hN x ha hb hc hp).2
  have hz : Tendsto (fun i => c i/N i) atTop (𝓝 0) :=
    hc.div_atTop (tendsto_natCast_atTop_atTop.comp hN)
  apply (Real.continuous_exp.continuousAt.tendsto.comp (((hc.pow 2).neg.mul hd).add h)).congr'
  filter_upwards [hc.eventually_const_lt hp,
    hz.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)] with i hi hh
  have hn := Nat.zero_lt_of_lt (x i).1.isLt
  have hprod := product_pos (by positivity : 0 ≤ c i/N i) hh.le (x i)
  simp only [Function.comp_apply]
  rw [Real.rpow_def_of_pos (by positivity : (0:ℝ) < N i),
    show -(c i^2) * ((siteDegree (x i):ℝ)/(N i:ℝ)^2 - (6/π^2)*log (N i:ℝ)) +
      (log (siteProduct (x i) (c i/N i)) + (c i/N i)^2 * siteDegree (x i)) =
      log (N i:ℝ)*((6/π^2)*c i^2) + log (siteProduct (x i) (c i/N i)) by
        rw [div_pow]; ring, Real.exp_add, Real.exp_log hprod]

theorem left_probability (hN : Tendsto N atTop atTop) (x : ∀ i, Point (N i))
    (hx : ∀ i, (x i).1.val = 0)
    (hb : Tendsto (fun i => unitCoord (x i).2) atTop (𝓝 y))
    (hc : Tendsto c atTop (𝓝 c₀)) (hp : 0 < c₀) :
    Tendsto (fun i => (N i:ℝ)^((6/π^2)*(c i)^2) * siteProduct (x i) (c i/N i))
      atTop (𝓝 (edgeH c₀ y)) := by
  have ha : Tendsto (fun i => unitCoord (x i).1) atTop (𝓝 0) := by simp [unitCoord,hx]
  exact normalized_site_limit hN x ha hb hc hp (left_degree_limit x hN hx hb)

theorem layer_probability (hN : Tendsto N atTop atTop) (x : ∀ i, Point (N i))
    (ht : 0 < t) (hy : y ∈ Set.Ioo (0:ℝ) 1)
    (ha : Tendsto (fun i => depthScale (N i) (x i).1.val) atTop (𝓝 t))
    (hb : Tendsto (fun i => unitCoord (x i).2) atTop (𝓝 y))
    (hc : Tendsto c atTop (𝓝 c₀)) (hp : 0 < c₀) :
    Tendsto (fun i => (N i:ℝ)^((6/π^2)*(c i)^2) * siteProduct (x i) (c i/N i))
      atTop (𝓝 (edgeH c₀ y * Real.exp (-(6/π^2)*c₀^2*t))) := by
  rw [edgeH,← Real.exp_add,show -(c₀^2)*(edgeD y + y*(1-y)) + raySeries c₀ 0 y +
    -(6/π^2)*c₀^2*t = -(c₀^2)*(edgeD y + y*(1-y)+(6/π^2)*t) + raySeries c₀ 0 y by ring]
  exact normalized_site_limit hN x (depth_small hN ha).1 hb hc hp
    (layer_degree_limit hN x ht hy ha hb)

theorem layer_site_mass (hN : Tendsto N atTop atTop) (x : ∀ i, Point (N i))
    (ht : 0 < t) (hy : y ∈ Set.Ioo (0:ℝ) 1)
    (ha : Tendsto (fun i => depthScale (N i) (x i).1.val) atTop (𝓝 t))
    (hb : Tendsto (fun i => unitCoord (x i).2) atTop (𝓝 y))
    (hc : Tendsto c atTop (𝓝 c₀)) (hp : 0 < c₀) :
    Tendsto (fun i => (N i:ℝ) * (N i:ℝ)^((6/π^2)*(c i)^2) *
      ∑ S ∈ (univ : Finset (Point (N i))).powerset.filter
        (fun S => x i ∈ iso (triples (N i)) S), bernWeight univ (c i/N i) S)
      atTop (𝓝 (c₀ * (edgeH c₀ y * Real.exp (-(6/π^2)*c₀^2*t)))) := by
  apply (hc.mul (layer_probability hN x ht hy ha hb hc hp)).congr
  intro i
  have hn := Nat.zero_lt_of_lt (x i).1.isLt
  rw [site_mass,siteProduct]
  field_simp
  ring

end
end Conditioning.Square
