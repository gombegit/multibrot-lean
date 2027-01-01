/- Every actual intrinsic rational ray eventually landing on the
marked dividing fixed point has a genuine global physical ray
lift in each positive parent residue, with the full intrinsic
phase limit through the same phase chart. True marked inverse
bijection and prescribed regular physical ray preimage, not
symbolic tuning. -/
module
public import GeneralMultibrot.ActualHybridRegularLift
public import GeneralMultibrot.ActualDLGlobalPositivePhaseChart
public import GeneralMultibrot.ActualExactPreimageRayPhase
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualHybridRegularLift GeneralMultibrot.ActualHybridMarkedPreimagePhases
open GeneralMultibrot.ActualAllResidueParentChart GeneralMultibrot.ActualDLPhysicalFatComponents
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.DynamicalRays GeneralMultibrot.RationalRayLanding
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualLittleFillProperties GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualExactPreimageRayPhase GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualLandingPhasePeriod
namespace GeneralMultibrot.ActualDLPositiveEventualAccessOnto
set_option maxHeartbeats 2200000

/-- Lift a single true model eventual phase, including the
positive-residue phase tail. Retain exact physical landing and
full model Böttcher phase convergence. -/
theorem actual_positive_eventual_model_access {d p q m:ℕ}(hd:2≤d)(hp:0<p)(hq:0<q)
    {c a b x:ℂ}(hc:c∈multibrotSet d)(ha:a∈multibrotSet d)(P:MarkedReturnData d p c)
    (J:ℂ≃ₜℂ)(hJ0:J 0=0)(hConj:∀z∈P.L.U,J ((criticalIter d c)^[p] z)=criticalIter d a (J z))
    (hImg:J ''littleFill P.L=filledJuliaSet d a)
    (hb:b∈littleFill P.L)(hAvoid:∀j:ℕ,0<j→(criticalIter d c)^[j] 0≠b)
    (hAnchor:∀v:ℂ,‖v‖=1→
      Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a v) (𝓝[>] 0) (𝓝 (J b))→
      ∃u:ℂ,‖u‖=1∧u^(d^(p*q))=u∧
        Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 b)∧
        Tendsto (fun t=>globalPhi d hd a (J (rayPt (fun p=>globalChi d hd p.1 p.2) c u t))) (𝓝[>] 0) (𝓝 v))
    (i:Fin p){A:ℝ}(hA:A∈landingAngles d hd a x)(hxb:(criticalIter d a)^[m] x=J b):
    let K:=(criticalIter d c)^[i.val+1] ''littleFill P.L
    let G:=(criticalIter d c)^[p-i.val-1]
    ∃z∈K,∃B:ℝ,J (G z)=x∧B∈landingAngles d hd c z∧
      Tendsto (fun t=>globalPhi d hd a (J (G (physicalStrip hd c (t,B))))) (𝓝[>] 0) (𝓝 (phaseAngle A))∧
      ∃u:ℂ,‖u‖=1∧u^(d^(p*q))=u∧
        Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 b)∧
        Tendsto (fun t=>globalPhi d hd a (J (rayPt (fun p=>globalChi d hd p.1 p.2) c u t))) (𝓝[>] 0) (𝓝 ((phaseAngle A)^(d^m)))∧
        (phaseAngle B)^(d^((p-i.val-1)+p*m))=u:=by
  let f:=criticalIter d c
  let g:=criticalIter d a
  let K:=f^[i.val+1] ''littleFill P.L
  let G:=f^[p-i.val-1]
  let v:ℂ:=(phaseAngle A)^(d^m)
  have hv:‖v‖=1:=by simp[v,norm_pow,norm_phaseAngle]
  have hvRay:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a v) (𝓝[>] 0) (𝓝 (J b)):=by
    have hh:=image_ray_lands hd (globalChart d hd) ha (norm_phaseAngle A) m hA
    exact hxb ▸ hh
  obtain ⟨u,hu,huP,huRay,huLim⟩:=hAnchor v hv hvRay
  obtain ⟨H,hHb,hH⟩:=actual_hybrid_marked_preimage_phase_bijection_of_avoids hd hp hq hc ha P.L P.zero
    hJ0 J.continuous.continuousOn J.injective.injOn P.L.Uopen (littleFill_subset_U P.L) subset_rfl hConj hImg hb
    hu huP hv huRay hvRay huLim hAvoid
  obtain ⟨w,hw,hEq⟩:=hHb.surjOn (show phaseAngle A∈{z:ℂ|z^(d^m)=v} from rfl)
  have hHprop:=hH w hw
  obtain ⟨hwN,hwP,z₀,hz₀,hFz,hzRay⟩:=hw
  have hWL:= hHprop.1
  have hWR:= hHprop.2 z₀ hz₀ hFz hzRay
  have hX:J z₀=x:=tendsto_nhds_unique (hEq ▸ hWR) hA
  have hWLim:Tendsto (fun t=>globalPhi d hd a (J (rayPt (fun p=>globalChi d hd p.1 p.2) c w t))) (𝓝[>] 0) (𝓝 (phaseAngle A)):=
    hEq ▸ hWL
  obtain ⟨V,V',hT,hKc,hKG,hVo,hV'o,hKV,hV'V,hTc,hTi,hTo,hTimg,hTconj,_⟩:=
    actual_parent_chart_every_residue hd hp i.isLt P.L P.component P.connected P.bounded P.full P.skip P.zero
      J.continuous.continuousOn J.injective.injOn (fun U hU _=>J.isOpenMap U hU) P.L.Uopen
      (littleFill_subset_U P.L) subset_rfl hConj hImg
  obtain ⟨z,hz,hGz⟩:=hT.symm ▸ hz₀
  obtain ⟨B₀,hB₀⟩:=exists_real_angle hwN
  have hB₀L:B₀∈landingAngles d hd c z₀:=by
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle B₀)) (𝓝[>] 0) (𝓝 z₀)
    rw[hB₀];exact hzRay
  obtain ⟨B,hBL,hBP⟩:=iterate_preimage_of_landing_ray_exact_phase hd hc hB₀L
    (show orbitPoint d c z (p-i.val-1)=z₀ from hGz)
  have hBpow:(phaseAngle B)^(d^((p-i.val-1)+p*m))=u:=by rw[pow_add,pow_mul,hBP,hB₀];exact hwP
  refine ⟨z,hz,B,(congrArg J hGz).trans hX,hBL,?_,u,hu,huP,huRay,huLim,hBpow⟩
  let D:ℝ:=(d:ℝ)^(p-i.val-1)
  have hD:0<D:=by positivity
  have hMul:Tendsto (fun t:ℝ=>D*t) (𝓝[>] 0) (𝓝[>]0):=by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
    · have h:Continuous (fun t:ℝ=>D*t):=continuous_const.mul continuous_id
      simpa only[mul_zero] using h.continuousAt.tendsto.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    · exact (show ∀ᶠ t in 𝓝[>] (0:ℝ),0<t from self_mem_nhdsWithin).mono fun t ht=>mul_pos hD ht
  have hLim:=hWLim.comp hMul
  refine hLim.congr' ?_
  filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with t ht
  change 0<t at ht
  change globalPhi d hd a (J (rayPt (fun p=>globalChi d hd p.1 p.2) c w (D*t)))=
    globalPhi d hd a (J (G (physicalStrip hd c (t,B))))
  congr 2
  rw[physicalStrip_eq_angle_ray]
  change rayPt (fun p=>globalChi d hd p.1 p.2) c w (D*t)=
    f^[p-i.val-1] (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle B) t)
  rw[map_iterate_ray hd (globalChart d hd) hc (norm_phaseAngle B) ht,hBP,hB₀]

end GeneralMultibrot.ActualDLPositiveEventualAccessOnto
