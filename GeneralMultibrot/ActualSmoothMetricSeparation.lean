/- Uniform metric separation from a true C¹ cutoff of bounded
energy, for a connected inner set and a full bounded source. -/
module
public import GeneralMultibrot.ActualPulledSmoothCutoff
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open scoped Real ENNReal ContDiff
open GeneralMultibrot
open GeneralMultibrot.CanonicalGauss
open GeneralMultibrot.ActualCutoffColumnEnergy
namespace GeneralMultibrot.ActualCircleEnergySeparation

theorem actual_smooth_metric_separation {U K:Set ℂ}
    (hK:IsPreconnected K)(hOut:IsPreconnected Uᶜ)(hU:IsBounded U)
    {v:ℂ→ℝ}(hv:ContDiff ℝ 1 v)(hOne:∀z∈K,v z=1)(hZero:∀z∉U,v z=0)
    {E:ℝ}(hE0:0≤E)(hEnergy:(∫⁻z,ENNReal.ofReal (‖W v z‖^2))≤ENNReal.ofReal E)
    {p t q:ℂ}(hp:p∈K)(ht:t∈K)(hq:q∉U):
    dist p t*Real.exp (-(2*π*E+1))≤dist p q:=by
  let R:=dist p t
  let g:ℂ→ℝ≥0∞:=fun z=>ENNReal.ofReal ‖W v z‖
  by_cases hR:0<R
  · have hg:Measurable g:=(continuous_W_of_one hv).norm.measurable.ennreal_ofReal
    have hEn:(∫⁻z,g z^2)≤ENNReal.ofReal E:=by
      simp only [g,←ENNReal.ofReal_pow (norm_nonneg _)]
      exact hEnergy
    obtain ⟨B,hB⟩:=Metric.isBounded_iff_subset_closedBall p |>.mp hU
    let w:ℂ:=p+((max B R+1:ℝ):ℂ)
    have hBR:0<max B R+1:=by linarith [le_max_right B R]
    have hwD:dist w p=max B R+1:=by
      rw [dist_eq_norm,show w-p=((max B R+1:ℝ):ℂ) by dsimp [w];ring,
        Complex.norm_real,Real.norm_of_nonneg hBR.le]
    have hw:w∉U:=by
      intro H
      have h:=mem_closedBall.1 (hB H)
      rw [hwD] at h
      linarith [le_max_left B R]
    have hCross:∀ρ∈Ioo (dist p q) R,1≤TauCeti.circleLIntegral g p ρ:=by
      intro ρ hρ
      have hρ0:0<ρ:=(dist_nonneg (x:=p) (y:=q)).trans_lt hρ.1
      obtain ⟨y,hy,ey⟩:=hK.intermediate_value hp ht (f:=fun z=>dist z p)
        (by fun_prop) (show ρ∈Icc (dist p p) (dist t p) by
          rw [dist_self,dist_comm t p]; exact ⟨hρ0.le,hρ.2.le⟩)
      obtain ⟨x,hx,ex⟩:=hOut.intermediate_value (show q∈Uᶜ from hq)
        (show w∈Uᶜ from hw) (f:=fun z=>dist z p) (by fun_prop)
        (show ρ∈Icc (dist q p) (dist w p) by
          rw [dist_comm q p,hwD]; exact ⟨hρ.1.le,by linarith [hρ.2,le_max_right B R]⟩)
      exact actual_smooth_cut_circle_oscillation (hv.differentiable (by simp)) p hρ0
        (mem_sphere.2 ex) (mem_sphere.2 ey) (hZero x hx) (hOne y hy)
    exact actual_circle_energy_separation hg hE0 hR p hEn hCross
  · have he:R=0:=le_antisymm (not_lt.1 hR) dist_nonneg
    change R*Real.exp _≤_
    rw [he,zero_mul]
    exact dist_nonneg

end GeneralMultibrot.ActualCircleEnergySeparation
