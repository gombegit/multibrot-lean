/- Ordinary exterior collar from any true smooth physical cutoff of bounded energy, no ring coordinate assumption. -/
module
public import GeneralMultibrot.ActualGenericExteriorCutEnergy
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

theorem actual_generic_exterior_metric_separation {U K:Set ℂ}
    (hKU:K⊆U)(hU:Bornology.IsBounded U)(hOut:IsPreconnected Uᶜ)
    {u:ℂ→ℝ}(hu:ContDiff ℝ 1 u)(hNear:∀z∈K,u=ᶠ[𝓝 z] fun _=>1)
    (hZero:∀z∉U,u z=0)
    {φ θ:ℂ→ℂ}(E:ExteriorPair K φ θ)
    {B:ℝ}(hB:0≤B)(hEn:(∫⁻z,ENNReal.ofReal (‖CanonicalGauss.W u z‖^2))≤ENNReal.ofReal B)
    {q:ℂ}(hq:q∉U):
    1+Real.exp (-(2*π*B+1))≤‖θ q‖:=by
  let v:=genericExteriorCut u φ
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
  have hv:ContDiff ℝ 1 v:=actual_generic_exterior_cut_contDiff hu hNear E
  have hd:=hv.differentiable (by simp)
  have hW:Continuous (CanonicalGauss.W v):=by
    unfold CanonicalGauss.W
    exact (Complex.continuous_ofReal.comp
      ((hv.continuous_fderiv_apply one_ne_zero).comp (continuous_id.prodMk continuous_const))).sub
        (continuous_const.mul (Complex.continuous_ofReal.comp
          ((hv.continuous_fderiv_apply one_ne_zero).comp (continuous_id.prodMk continuous_const))))
  have hg:Measurable g:=hW.norm.measurable.ennreal_ofReal
  have hEnergy:(∫⁻z,g z^2)≤ENNReal.ofReal B:=by
    simp only [g,←ENNReal.ofReal_pow (norm_nonneg _)]
    exact actual_generic_exterior_cut_energy hu hNear E hEn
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
    obtain ⟨ξ,hξ,eξ⟩:=hx
    have hξK:=hOK hξ
    have hxV:v x=0:=by
      rw [←eξ]
      change genericExteriorCut u φ (θ ξ)=0
      simp only [genericExteriorCut,if_pos (E.theta_maps hξK),E.right ξ hξK]
      exact hZero ξ hξ
    have hyV:v y=1:=by
      simp [v,genericExteriorCut,show y∉exterior from not_lt.2 hyN]
    exact actual_smooth_cut_circle_oscillation hd p hρ0 (mem_sphere.2 ex) (mem_sphere.2 hyD) hxV hyV
  have H:=actual_circle_energy_separation hg hB
    (by norm_num:0<(1:ℝ)) p hEnergy hCross
  simp only [one_mul] at H
  change 1+Real.exp (-(2*π*B+1))≤‖Q‖
  linarith
end GeneralMultibrot.ActualCircleEnergySeparation
