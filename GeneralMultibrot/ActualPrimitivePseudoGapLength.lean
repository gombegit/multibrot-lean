/- Actual corrected-return physical gap length: the selected true target
strip lift is real smooth because the corrected iterate is C¹,
not because the corrected map is holomorphic. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoMetricControl
public import GeneralMultibrot.PrimitiveProperHomotopyTails
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function Metric MeasureTheory
open scoped ENNReal Classical
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount GeneralMultibrot.ActualPrimitivePseudoUniformMetricTests
namespace GeneralMultibrot.ActualPrimitivePseudoGapLength
set_option autoImplicit false
set_option maxHeartbeats 2500000
theorem actual_selected_lift_velocity {U:Set ℂ}{P:ℂ→ℂ}{J:Set ℝ}{f g v:ℝ→ℂ}
    (hU:IsOpen U)(hJ:IsOpen J)(hP:DifferentiableOn ℂ P U)(hPn:∀z∈U,deriv P z≠0)
    (hV:∀t∈J,HasDerivAt g (v t) t)(hVc:ContinuousOn v J)
    (hFc:ContinuousOn f J)(hFm:MapsTo f J U)(hEq:∀t∈J,P (f t)=g t):
    (∀t∈J,HasDerivAt f (v t/deriv P (f t)) t)∧ContinuousOn (fun t=>v t/deriv P (f t)) J:=by
  have hD:ContinuousOn (fun t=>deriv P (f t)) J:=((hP.analyticOnNhd hU).deriv.continuousOn.comp hFc hFm)
  refine ⟨?_,hVc.div hD (fun t ht=>hPn _ (hFm ht))⟩
  intro t ht
  have hStrict:HasStrictDerivAt P (deriv P (f t)) (f t):=(hP.analyticAt (hU.mem_nhds (hFm ht))).hasStrictDerivAt
  have hn:=hPn _ (hFm ht)
  have hLoc:=hStrict.to_localInverse hn
  rw [hEq t ht] at hLoc
  have hComp:=hLoc.hasDerivAt.scomp t (hV t ht)
  have hInv:=(hStrict.hasStrictFDerivAt_equiv hn).eventually_left_inverse
  have hN:(fun u=>hStrict.localInverse P (deriv P (f t)) (f t) hn (g u))=ᶠ[𝓝 t] f:=by
    filter_upwards [(hFc.continuousAt (hJ.mem_nhds ht)).eventually hInv,hJ.mem_nhds ht] with u hu huJ
    rw [hEq u huJ] at hu
    exact hu
  have hRes:=hComp.congr_of_eventuallyEq hN.symm
  simpa [smul_eq_mul,div_eq_mul_inv] using hRes


theorem actual_pseudo_source_based_gap_unit_length {Y:Set ℂ}{N:Filter ℂ}{Q P R F:ℂ→ℂ}{k ε:ℝ}{C:Set ℝ}{ρ:ℂ→ℝ≥0∞}
    (A:AF Y N Q k)(hF:ContDiff ℝ 1 F)(hε:0≤ε)
    (hMetric:QRTargetLiftMetricControl P R k ε C ρ)
    {g v:ℝ→ℂ}(hV:∀t∈Ioo 0 1,HasDerivAt g (v t) t)(hVc:ContinuousOn v (Ioo 0 1))
    (z:C(J,ℂ))(s t:J)(hst:(s:ℝ)<(t:ℝ))(hZ:∀u,z u∈S k)
    (hPath:∀u:J,Q (z u)=F (g u))(hPhys:∀u:J,g u=P (R (z u)))
    (h0:(z s).im≤ε*k)(h1:(1-ε)*k≤(z t).im)(hC:-(z t).re/k∈C):
    1≤∫⁻u in Ioo (0:ℝ) 1,ρ (g u)*‖v u‖ₑ:=by
  classical
  let ζ:ℝ→ℂ:=fun u=>if hu:u∈J then z ⟨u,hu⟩ else 0
  have hzEq(u:J):ζ (u:ℝ)=z u:=by
    unfold ζ
    rw [dif_pos u.property]
  have hζc:ContinuousOn ζ J:=by
    rw [continuousOn_iff_continuous_restrict]
    convert z.continuous using 1
    funext u;exact hzEq u
  have hζm:MapsTo ζ J (S k):=fun u hu=>(hzEq ⟨u,hu⟩).symm ▸ hZ ⟨u,hu⟩
  have hZP(u:ℝ)(hu:u∈J):Q (ζ u)=F (g u):=by rw [hzEq ⟨u,hu⟩];exact hPath ⟨u,hu⟩
  let w:ℝ→ℂ:=fun u=>fderiv ℝ F (g u) (v u)
  have hW(u:ℝ)(hu:u∈J):HasDerivAt (F∘g) (w u) u:=by
    exact ((hF.differentiable (by norm_num) (g u)).hasFDerivAt.comp_hasDerivAt u (hV u hu))
  have hgC:ContinuousOn g J:=fun u hu=>(hV u hu).continuousAt.continuousWithinAt
  have hFD:Continuous (fderiv ℝ F):=hF.continuous_fderiv (by norm_num)
  have hwc:ContinuousOn w J:=(hFD.comp_continuousOn hgC).clm_apply hVc
  have hζV:=actual_selected_lift_velocity (isOpen_S _) isOpen_Ioo A.diff A.deriv_ne hW hwc hζc hζm hZP
  have hSub:Icc (s:ℝ) (t:ℝ)⊆J:=fun u hu=>⟨s.2.1.trans_le hu.1,hu.2.trans_lt t.2.2⟩
  have hTest:=hMetric (ζ:=ζ) (ζ':=fun u=>w u/deriv Q (ζ u)) (γ:=g) (v:=v) hst
    (fun u hu=>hζV.1 u (hSub hu)) (hζV.2.mono hSub) (fun u hu=>hζm (hSub hu))
    (by rw [hzEq s];exact h0) (by rw [hzEq t];exact h1)
    (by rw [hzEq t,infDist_zero_of_mem hC];exact hε)
    (fun u hu=>by rw [hzEq ⟨u,hSub hu⟩];exact hPhys ⟨u,hSub hu⟩) (fun u hu=>hV u (hSub hu))
  exact hTest.trans (lintegral_mono_set (fun u hu=>hSub (Ioc_subset_Icc_self hu)))


end GeneralMultibrot.ActualPrimitivePseudoGapLength
