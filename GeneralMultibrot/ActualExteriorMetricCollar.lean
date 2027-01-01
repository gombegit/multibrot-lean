/- A bound on real annular height forces a round equipotential collar
of definite ordinary exterior height, uniformly in the physical continuum. -/
module
public import GeneralMultibrot.ActualExteriorCutEnergy
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open scoped Real ENNReal ContDiff
open GeneralMultibrot
open GeneralMultibrot.ActualAnnularEquilibriumEnergy
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualAnalyticRingLevel
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ExteriorWinding (exterior)
namespace GeneralMultibrot.ActualCircleEnergySeparation

theorem actual_exterior_metric_separation {U K:Set ℂ}
    (hK:IsCompact K)(hKU:K⊆U)(hU:Bornology.IsBounded U)(hOut:IsPreconnected Uᶜ)
    {C:RingCoordinates U K}(M:MarkedRingHeight C)
    {φ θ:ℂ→ℂ}(E:ExteriorPair K φ θ)
    {L:ℝ}(hL0:0≤L)(hL:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L)
    {q:ℂ}(hq:q∉U):
    1+Real.exp (-(32*π*L^2/C.h+1))≤‖θ q‖:=by
  let v:=exteriorCut M φ
  let g:ℂ→ℝ≥0∞:=fun z=>ENNReal.ofReal ‖CanonicalGauss.W v z‖
  let Q:=θ q
  have hqK:q∈Kᶜ:=fun H=>hq (hKU H)
  have hQ:1<‖Q‖:=E.theta_maps hqK
  let p:ℂ:=Q/(‖Q‖:ℂ)
  have hp:‖p‖=1:=by simp [p,norm_div,abs_of_pos (one_pos.trans hQ),ne_of_gt (one_pos.trans hQ)]
  have hpQ:dist p Q=‖Q‖-1:=by
    rw [dist_comm,dist_eq_norm,show Q-p=((‖Q‖-1:ℝ):ℂ)*p by
      dsimp [p]; push_cast; field_simp [ofReal_ne_zero.2 (one_pos.trans hQ).ne'],
      norm_mul,norm_real,Real.norm_of_nonneg (sub_nonneg.2 hQ.le),hp,mul_one]
  have hh:=C.chart.af.h_pos
  have hv:ContDiff ℝ 1 v:=actual_exterior_cut_contDiff M E
  have hd:=hv.differentiable (by simp)
  have hW:Continuous (CanonicalGauss.W v):=by
    unfold CanonicalGauss.W
    exact (Complex.continuous_ofReal.comp
      ((hv.continuous_fderiv_apply one_ne_zero).comp (continuous_id.prodMk continuous_const))).sub
        (continuous_const.mul (Complex.continuous_ofReal.comp
          ((hv.continuous_fderiv_apply one_ne_zero).comp (continuous_id.prodMk continuous_const))))
  have hg:Measurable g:=hW.norm.measurable.ennreal_ofReal
  have hEnergy:(∫⁻z,g z^2)≤ENNReal.ofReal (16*L^2/C.h):=by
    simp only [g,←ENNReal.ofReal_pow (norm_nonneg _)]
    exact actual_exterior_cut_energy M E hL0 hL
  let Out:=θ '' Uᶜ
  have hOK:Uᶜ⊆Kᶜ:=fun z hz H=>hz (hKU H)
  have hOutC:IsPreconnected Out:=hOut.image _ (E.theta_diff.continuousOn.mono hOK)
  have hQOut:Q∈Out:=⟨q,hq,rfl⟩
  have hFar:∀ᶠ z in cobounded ℂ,z∉U ∧ 2<‖θ z‖:=by
    filter_upwards [Bornology.isBounded_def.mp hU,
      (tendsto_norm_cobounded_atTop.comp E.theta_far).eventually (eventually_gt_atTop 2)] with z hz hZ
    exact ⟨hz,hZ⟩
  obtain ⟨z,hz,hZ⟩:=hFar.exists
  let W:=θ z
  have hWOut:W∈Out:=⟨z,hz,rfl⟩
  have hWp:1≤dist W p:=by
    have hT:=dist_triangle W p 0
    rw [dist_zero_right,dist_zero_right,hp] at hT
    change 2<‖W‖ at hZ
    linarith
  have hCross:∀ρ∈Ioo (‖Q‖-1) (1:ℝ),1≤TauCeti.circleLIntegral g p ρ:=by
    intro ρ hρ
    have hρ0:0<ρ:=(sub_pos.2 hQ).trans hρ.1
    let y:ℂ:=((1-ρ:ℝ):ℂ)*p
    have hyN:‖y‖≤1:=by
      dsimp [y]
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.2 hρ.2.le),hp,mul_one]
      linarith
    have hyD:dist y p=ρ:=by
      rw [dist_eq_norm,show y-p=(-ρ:ℝ)*p by dsimp [y];push_cast;ring,
        norm_mul,Complex.norm_real,norm_neg,Real.norm_of_nonneg hρ0.le,hp,mul_one]
    obtain ⟨x,hx,ex⟩:=hOutC.intermediate_value hQOut hWOut
      (f:=fun w=>dist w p) (by fun_prop) (show ρ∈Icc (dist Q p) (dist W p) by
        rw [dist_comm Q p,hpQ]; exact ⟨hρ.1.le,hρ.2.le.trans hWp⟩)
    obtain ⟨u,hu,eu⟩:=hx
    have huK:=hOK hu
    have hxV:v x=0:=by
      rw [←eu]
      change exteriorCut M φ (θ u)=0
      simp only [exteriorCut,if_pos (E.theta_maps huK),E.right u huK]
      exact smoothCut_zero M (by rw [M.high u hu];norm_num)
    have hyV:v y=1:=by
      simp [v,exteriorCut,show y∉exterior from not_lt.2 hyN]
    exact actual_smooth_cut_circle_oscillation hd p hρ0 (mem_sphere.2 ex) (mem_sphere.2 hyD) hxV hyV
  have H:=actual_circle_energy_separation hg (show 0≤16*L^2/C.h by positivity)
    (by norm_num:0<(1:ℝ)) p hEnergy hCross
  simp only [one_mul] at H
  have he:2*π*(16*L^2/C.h)+1=32*π*L^2/C.h+1:=by ring
  rw [he] at H
  change 1+Real.exp (-(32*π*L^2/C.h+1))≤‖Q‖
  linarith

end GeneralMultibrot.ActualCircleEnergySeparation
