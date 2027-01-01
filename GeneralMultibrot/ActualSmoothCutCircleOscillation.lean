/- An actual gradient crosses every full circle on which a smooth
cutoff assumes both boundary values. No regularity of boundaries. -/
module
public import GeneralMultibrot.ActualCircleEnergySeparation
public import GeneralMultibrot.CanonicalAccessShadow
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real ENNReal
open GeneralMultibrot
namespace GeneralMultibrot.ActualCircleEnergySeparation

theorem actual_smooth_cut_circle_oscillation {v:ℂ→ℝ}
    (hv:Differentiable ℝ v) (ζ:ℂ) {ρ:ℝ}(hρ:0<ρ)
    {x y:ℂ}(hx:x∈sphere ζ ρ)(hy:y∈sphere ζ ρ)
    (h0:v x=0)(h1:v y=1):
    1≤TauCeti.circleLIntegral (fun z=>ENNReal.ofReal ‖CanonicalGauss.W v z‖) ζ ρ:=by
  let T:=Ioc (-π) π
  let f:ℝ→ℝ:=v ∘ circleMap ζ ρ
  have hT:circleMap ζ ρ '' T=sphere ζ ρ:=by
    change circleMap ζ ρ '' Ioc (-π) π=sphere ζ ρ
    have he:Ioc (-π) π=Ioc (-π) ((-π)+2*π):=by congr 1; ring
    rw [he,(periodic_circleMap ζ ρ).image_Ioc Real.two_pi_pos,range_circleMap,abs_of_pos hρ]
  obtain ⟨tx,htx,etx⟩:=hT.symm ▸ hx
  obtain ⟨ty,hty,ety⟩:=hT.symm ▸ hy
  have hfx:f tx=0:=by simp [f,etx,h0]
  have hfy:f ty=1:=by simp [f,ety,h1]
  have hfc:Continuous f:=hv.continuous.comp (continuous_circleMap _ _)
  have hi:Icc (0:ℝ) 1⊆f '' T:=by
    intro a ha
    obtain ⟨t,ht,he⟩:=isPreconnected_Ioc.intermediate_value htx hty (f:=f) hfc.continuousOn
      (show a∈Icc (f tx) (f ty) by rwa [hfx,hfy])
    exact ⟨t,ht,he⟩
  have hm:1≤volume (f '' T):=by
    calc
      _=volume (Icc (0:ℝ) 1):=by simp
      _≤_:=measure_mono hi
  have hd : ∀t:ℝ,HasDerivAt f (deriv f t) t ∧
      |deriv f t|≤ρ*‖CanonicalGauss.W v (circleMap ζ ρ t)‖:=by
    intro t
    let w:=circleMap 0 ρ t*I
    let L:=fderiv ℝ v (circleMap ζ ρ t)
    have hh:HasDerivAt f (L w) t:=
      (hv _).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_circleMap ζ ρ t)
    have he:L w=(CanonicalGauss.W v (circleMap ζ ρ t)*w).re:=by
      rw [CanonicalGauss.fderiv_split L w,CanonicalGauss.W]
      simp [L]; ring
    refine ⟨hh.deriv ▸ hh,?_⟩
    rw [hh.deriv,he]
    calc
      _≤‖CanonicalGauss.W v (circleMap ζ ρ t)*w‖:=Complex.abs_re_le_norm _
      _=ρ*‖CanonicalGauss.W v (circleMap ζ ρ t)‖:=by
        simp [w,norm_circleMap_zero,abs_of_pos hρ,mul_comm]
  have hdF:∀t∈T,HasFDerivWithinAt f (ContinuousLinearMap.toSpanSingleton ℝ (deriv f t)) T t:=
    fun t _=>(hd t).1.hasFDerivAt.hasFDerivWithinAt
  refine hm.trans ((addHaar_image_le_lintegral_abs_det_fderiv volume measurableSet_Ioc hdF).trans ?_)
  rw [TauCeti.circleLIntegral_eq_lintegral_Ioc _ ζ ρ (-π),
    show -π+2*π=π by ring,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun t=>?_
  rw [←ENNReal.ofReal_mul hρ.le]
  exact ENNReal.ofReal_le_ofReal (by simpa [ContinuousLinearMap.det] using (hd t).2)

end GeneralMultibrot.ActualCircleEnergySeparation
