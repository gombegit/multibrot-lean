/- Recovery reconstruction: actual omitted path metric on a relative
holomorphic sewn return. The checked primitive metric velocity proof
only needs the actual local differentiability on the source; no
entire-function premise is used. -/
module
public import GeneralMultibrot.ActualPrimitiveOmittedGapChain
public import GeneralMultibrot.ActualALSewnThinFiberBound
public import GeneralMultibrot.CanonicalActualALCoverPinning
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function MeasureTheory Metric
open scoped Classical ENNReal
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitiveSmoothLiftVelocity GeneralMultibrot.ActualPrimitiveMarkedGapLength
open GeneralMultibrot.ActualPrimitiveEndMetricPhysicalCoordinate
open GeneralMultibrot.CanonicalActualALCoverPinning GeneralMultibrot.CanonicalPeriodicGapArea
namespace GeneralMultibrot.ActualALSewnOmittedGapMetric
set_option maxHeartbeats 2400000

theorem actual_sewn_source_based_gap_unit_length {Y W:Set ℂ}{N:Filter ℂ}{Q P R F:ℂ→ℂ}{k ε:ℝ}{C:Set ℝ}{ρ:ℂ→ℝ≥0∞}
    (A:AF Y N Q k)(hWo:IsOpen W)(hF:DifferentiableOn ℂ F W)(hε:0≤ε)
    (hMetric:TargetLiftMetricControl P R k ε C ρ)
    {g v:ℝ→ℂ}(hV:∀t∈Ioo 0 1,HasDerivAt g (v t) t)(hVc:ContinuousOn v (Ioo 0 1))
    (hW:MapsTo g (Ioo 0 1) W)
    (z:C(J,ℂ))(s t:J)(hst:(s:ℝ)<(t:ℝ))(hZ:∀u,z u∈S k)
    (hPath:∀u:J,Q (z u)=F (g u))(hPhys:∀u:J,g u=P (R (z u)))
    (h0:(z s).im≤ε*k)(h1:(1-ε)*k≤(z t).im)(hC:-(z t).re/k∈C):
    1≤∫⁻u in Ioo (0:ℝ) 1,ρ (g u)*‖v u‖ₑ:=by
  let ζ:ℝ→ℂ:=fun u=>if hu:u∈J then z ⟨u,hu⟩ else 0
  have hzEq(u:J):ζ (u:ℝ)=z u:=by unfold ζ;rw[dif_pos u.property]
  have hζc:ContinuousOn ζ J:=by
    rw[continuousOn_iff_continuous_restrict]
    convert z.continuous using 1
    funext u;exact hzEq u
  have hζm:MapsTo ζ J (S k):=fun u hu=>(hzEq ⟨u,hu⟩).symm ▸ hZ ⟨u,hu⟩
  have hZP(u:ℝ)(hu:u∈J):Q (ζ u)=F (g u):=by rw[hzEq ⟨u,hu⟩];exact hPath ⟨u,hu⟩
  let w:ℝ→ℂ:=fun u=>v u*deriv F (g u)
  have hWv(u:ℝ)(hu:u∈J):HasDerivAt (F∘g) (w u) u:=by
    simpa[w,smul_eq_mul] using (hF.differentiableAt (hWo.mem_nhds (hW hu))).hasDerivAt.scomp u (hV u hu)
  have hgC:ContinuousOn g J:=fun u hu=>(hV u hu).continuousAt.continuousWithinAt
  have hwc:ContinuousOn w J:=hVc.mul (((hF.analyticOnNhd hWo).deriv.continuousOn).comp hgC hW)
  have hζV:=actual_selected_lift_velocity (isOpen_S _) isOpen_Ioo A.diff A.deriv_ne hWv hwc hζc hζm hZP
  have hSub:Icc (s:ℝ) (t:ℝ)⊆J:=fun u hu=>⟨s.2.1.trans_le hu.1,hu.2.trans_lt t.2.2⟩
  have hTest:=hMetric (ζ:=ζ) (ζ':=fun u=>w u/deriv Q (ζ u)) (γ:=g) (v:=v) hst
    (fun u hu=>hζV.1 u (hSub hu)) (hζV.2.mono hSub) (fun u hu=>hζm (hSub hu))
    (by rw[hzEq s];exact h0) (by rw[hzEq t];exact h1)
    (by rw[hzEq t,infDist_zero_of_mem hC];exact hε)
    (fun u hu=>by rw[hzEq ⟨u,hSub hu⟩];exact hPhys ⟨u,hSub hu⟩) (fun u hu=>hV u (hSub hu))
  exact hTest.trans (lintegral_mono_set (fun u hu=>hSub (Ioc_subset_Icc_self hu)))

end GeneralMultibrot.ActualALSewnOmittedGapMetric
