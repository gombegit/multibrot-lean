/- Euclidean collar from actual annular height, for arbitrary full
compact continua and genuine ring coordinates. -/
module
public import GeneralMultibrot.ActualSmoothCutCircleOscillation
public import GeneralMultibrot.ContinuumBadSet
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real ENNReal ContDiff
open GeneralMultibrot
open GeneralMultibrot.ActualAnnularEquilibriumEnergy
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualAnalyticRingLevel
namespace GeneralMultibrot.ActualCircleEnergySeparation

theorem actual_annular_metric_separation {U K:Set ℂ}
    {C:RingCoordinates U K}(M:MarkedRingHeight C)
    (hK:IsPreconnected K)(hOut:IsPreconnected Uᶜ)
    (hU:Bornology.IsBounded U)
    {L:ℝ}(hL0:0≤L)(hL:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L)
    {p t q:ℂ}(hp:p∈K)(ht:t∈K)(hq:q∉U):
    dist p t*Real.exp (-(32*π*L^2/C.h+1))≤dist p q:=by
  let R:=dist p t
  let v:=smoothCut M
  let g:ℂ→ℝ≥0∞:=fun z=>ENNReal.ofReal ‖CanonicalGauss.W v z‖
  have hh:=C.chart.af.h_pos
  by_cases hR:0<R
  · have hv:ContDiff ℝ 1 v:=smoothCut_contDiff M
    have hDiff:=hv.differentiable (by simp)
    have hW:Continuous (CanonicalGauss.W v):=by
      unfold CanonicalGauss.W
      exact (Complex.continuous_ofReal.comp
        ((hv.continuous_fderiv_apply one_ne_zero).comp (continuous_id.prodMk continuous_const))).sub
          (continuous_const.mul (Complex.continuous_ofReal.comp
            ((hv.continuous_fderiv_apply one_ne_zero).comp (continuous_id.prodMk continuous_const))))
    have hg:Measurable g:=hW.norm.measurable.ennreal_ofReal
    have hEnergy:(∫⁻z,g z^2)≤ENNReal.ofReal (16*L^2/C.h):=by
      simp only [g,← ENNReal.ofReal_pow (norm_nonneg _)]
      exact actual_annular_cut_energy M hL0 hL
    obtain ⟨B,hB⟩:=Metric.isBounded_iff_subset_closedBall p |>.mp hU
    let w:ℂ:=p+((max B R+1:ℝ):ℂ)
    have hBR:0<max B R+1:=by linarith [le_max_right B R]
    have hwD:dist w p=max B R+1:=by
      rw [dist_eq_norm,show w-p=((max B R+1:ℝ):ℂ) by dsimp [w]; ring,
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
      exact actual_smooth_cut_circle_oscillation hDiff p hρ0
        (mem_sphere.2 ex) (mem_sphere.2 ey)
        (smoothCut_zero M (by rw [M.high x hx];norm_num))
        (smoothCut_one M (by rw [M.low y hy];norm_num))
    have H:=actual_circle_energy_separation hg (show 0≤16*L^2/C.h by positivity)
      hR p hEnergy hCross
    convert H using 1
    congr 2
    ring
  · have he:R=0:=le_antisymm (not_lt.1 hR) dist_nonneg
    change R*Real.exp _≤_
    rw [he,zero_mul]
    exact dist_nonneg

end GeneralMultibrot.ActualCircleEnergySeparation
