/- Exact identification of a prescribed physical ray, once its
absolute return phase reaches a marked periodic source anchor.
The actual regular model inverse ray is unique, so no arbitrary
choice of preimage digit can change the transferred phase. -/
module
public import GeneralMultibrot.ActualDLPositiveEventualAccessOnto
public import GeneralMultibrot.ActualHybridRegularLift
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open GeneralMultibrot.ActualHybridRegularLift GeneralMultibrot.ActualHybridMarkedPreimagePhases
open GeneralMultibrot.ActualAllResidueParentChart GeneralMultibrot.ActualDLPhysicalFatComponents
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.DynamicalRays GeneralMultibrot.RationalRayLanding
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualLittleFillProperties
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.ActualExactPreimageRayPhase GeneralMultibrot.ActualRayStripPullback
namespace GeneralMultibrot.ActualDLPositiveEventualAccessIdentify
set_option maxHeartbeats 2100000

/-- The global physical prescribed lift and its genuine model
lift with the same exact anchor must correspond, in any actual
positive old phase. -/
theorem actual_identify_positive_eventual_model_access {d p q m:ℕ}(hd:2≤d)(hp:0<p)(hq:0<q)
    {c a b x z:ℂ}(hc:c∈multibrotSet d)(ha:a∈multibrotSet d)(P:MarkedReturnData d p c)
    (J:ℂ≃ₜℂ)(hJ0:J 0=0)(hConj:∀z∈P.L.U,J ((criticalIter d c)^[p] z)=criticalIter d a (J z))
    (hImg:J ''littleFill P.L=filledJuliaSet d a)
    (hb:b∈littleFill P.L)(hAvoid:∀j:ℕ,0<j→(criticalIter d c)^[j] 0≠b)
    {u v:ℂ}(hu:‖u‖=1)(huP:u^(d^(p*q))=u)(hv:‖v‖=1)
    (huRay:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 b))
    (hvLim:Tendsto (fun t=>globalPhi d hd a (J (rayPt (fun p=>globalChi d hd p.1 p.2) c u t))) (𝓝[>] 0) (𝓝 v))
    (i:Fin p)(hz:z∈(criticalIter d c)^[i.val+1] ''littleFill P.L)
    {A B:ℝ}(hA:A∈landingAngles d hd a x)(hB:B∈landingAngles d hd c z)
    (hxb:(criticalIter d a)^[m] x=J b)(hX:J ((criticalIter d c)^[p-i.val-1] z)=x)
    (hAP:(phaseAngle A)^(d^m)=v)
    (hBP:(phaseAngle B)^(d^((p-i.val-1)+p*m))=u):
    Tendsto (fun t=>globalPhi d hd a (J (((criticalIter d c)^[p-i.val-1]) (physicalStrip hd c (t,B))))) (𝓝[>] 0) (𝓝 (phaseAngle A)):=by
  let f:=criticalIter d c
  let g:=criticalIter d a
  let F:=f^[p]
  let G:=f^[p-i.val-1]
  let z₀:=G z
  let w:ℂ:=(phaseAngle B)^(d^(p-i.val-1))
  have hw:‖w‖=1:=by simp[w,norm_pow,norm_phaseAngle]
  have hwP:w^(d^(p*m))=u:=by
    dsimp[w];rw[←pow_mul,←pow_add];exact hBP
  have hwRay:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c w) (𝓝[>] 0) (𝓝 z₀):=
    image_ray_lands hd (globalChart d hd) hc (norm_phaseAngle B) _ hB
  obtain ⟨V,V',hT,hKc,hKG,hVo,hV'o,hKV,hV'V,hTc,hTi,hTo,hTimg,hTconj,_⟩:=
    actual_parent_chart_every_residue hd hp i.isLt P.L P.component P.connected P.bounded P.full P.skip P.zero
      J.continuous.continuousOn J.injective.injOn (fun U hU _=>J.isOpenMap U hU) P.L.Uopen
      (littleFill_subset_U P.L) subset_rfl hConj hImg
  have hz₀:z₀∈littleFill P.L:=hT ▸ mem_image_of_mem _ hz
  have hFinv:MapsTo F (littleFill P.L) (littleFill P.L):=fun w hw=>littleFill_return_invariant P.L hw
  have hEq:∀j:ℕ,J (F^[j] z₀)=g^[j] (J z₀):=by
    intro j
    induction j with
    | zero=>rfl
    | succ j ih=>rw[iterate_succ_apply',iterate_succ_apply',hConj _ (littleFill_subset_U P.L ((hFinv.iterate j) hz₀)),ih]
  have hzB:F^[m] z₀=b:=J.injective (by rw[hEq,hX];exact hxb)
  have hvRay:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a v) (𝓝[>] 0) (𝓝 (J b)):=by
    have hh:=image_ray_lands hd (globalChart d hd) ha (norm_phaseAngle A) m hA
    rw[hAP] at hh;exact hxb ▸ hh
  obtain ⟨r,hrN,hrP,hrLim,hrRay⟩:=actual_hybrid_marked_preimage_phase hd hp hq hc ha P.L
    J.continuous.continuousOn J.injective.injOn P.L.Uopen (littleFill_subset_U P.L) subset_rfl hConj hImg hz₀ hzB
    hw hwP huP hwRay hvLim
  have hAvoidA:=actual_hybrid_model_critical_orbit_avoids P.L hp P.zero hb hJ0 J.injective.injOn
    (littleFill_subset_U P.L) hConj hAvoid
  have hReg:cycleMultiplier d a x m≠0:=regular_fiber_of_no_critical_orbit hd hAvoidA hxb
  have hrEq:r=phaseAngle A:=landing_power_injective hd (globalChart d hd) ha hReg hrN (norm_phaseAngle A)
    (hX ▸ hrRay) hA (hrP.trans hAP.symm)
  rw[hrEq] at hrLim
  let D:ℝ:=(d:ℝ)^(p-i.val-1)
  have hD:0<D:=by positivity
  have hMul:Tendsto (fun t:ℝ=>D*t) (𝓝[>] 0) (𝓝[>]0):=by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
    · have h:Continuous (fun t:ℝ=>D*t):=continuous_const.mul continuous_id
      simpa only[mul_zero] using h.continuousAt.tendsto.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
    · exact (show ∀ᶠ t in 𝓝[>] (0:ℝ),0<t from self_mem_nhdsWithin).mono fun t ht=>mul_pos hD ht
  refine (hrLim.comp hMul).congr' ?_
  filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with t ht
  change 0<t at ht
  change globalPhi d hd a (J (rayPt (fun p=>globalChi d hd p.1 p.2) c w (D*t)))=
    globalPhi d hd a (J (G (physicalStrip hd c (t,B))))
  congr 2
  rw[physicalStrip_eq_angle_ray]
  change rayPt (fun p=>globalChi d hd p.1 p.2) c w (D*t)=
    f^[p-i.val-1] (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle B) t)
  rw[map_iterate_ray hd (globalChart d hd) hc (norm_phaseAngle B) ht]

end GeneralMultibrot.ActualDLPositiveEventualAccessIdentify
