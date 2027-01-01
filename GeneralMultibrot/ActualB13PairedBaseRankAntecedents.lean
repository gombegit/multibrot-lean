/- Source-only. Actual paired complete raw mark matches produce the
same base ranked left and right ray antecedents, with their true
normalized angular limits. The matched endpoints are literal
census indices, not arbitrary raw-fiber vertices. -/
module
public import GeneralMultibrot.ActualB13PairedModelRawFiberPhaseMatch
public import GeneralMultibrot.ActualB13PairedRawCensusIntegerAlignment
public import GeneralMultibrot.ActualB13CompleteOriginalGridRegistry
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualAKLSAllDepthPhaseFamily
open GeneralMultibrot.ActualCommonMarkedInversePhaseSets GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualALHybridCompleteMarks GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait (physicalFullPulledPhases)
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
open GeneralMultibrot.CanonicalFullContinuum (actualRayLandingPairs)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 6000000

theorem actual_paired_base_rank_antecedents
    {d N n:ℕ}(hd:2≤d)(hn:0<n)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    {S:StrongPairedReturn d hd a b N}(C:SharedRelativeCharts S)(P:PhaseFamily C)
    (hAligned:∀j u,u∈physicalFullPulledPhases S.base.left j C.x→P.Ha j u=P.Hb j u)
    (hJa:IsHomeomorph C.Ca.J)(hJb:IsHomeomorph C.Cb.J)
    {α β:ℂ}(hα:α≠0)(hβ:β≠0)
    (hInf:Tendsto (fun z:ℂ=>C.Ca.J z/z) (cobounded ℂ) (𝓝 α))
    (hInG:Tendsto (fun z:ℂ=>C.Cb.J z/z) (cobounded ℂ) (𝓝 β))
    (Q:ℂ≃ₜℂ){X Y: Set ℂ}
    (hX:X⊆littleFill S.base.left.L)(hY:Y⊆littleFill S.base.right.L)
    {x y:ℂ}{A B A' B' H H':ℝ}{Ka Kb Wa Wb:Set ℂ}
    (Ra:RawRankCensus hd C.Ca.a n x A B H Ka Wa)
    (Rb:RawRankCensus hd C.Cb.a n y A' B' H' Kb Wb)
    (hAB:A<B)(hBA:B<A+1)(hAB':A'<B')(hBA':B'<A'+1)
    (hPA:phaseAngle A=phaseAngle A')(hPB:phaseAngle B=phaseAngle B')
    (hy:(criticalIter d C.Cb.a)^[n] y=y)
    (hA:TrueGlobalMarkMatch hd a C.Ca.a C.Ca.J X (C.Ca.J '' X))
    (hB:TrueGlobalMarkMatch hd b C.Cb.a C.Cb.J Y (C.Cb.J '' Y))
    (hImgA:C.Ca.J '' X=range Ra.v)(hImgB:C.Cb.J '' Y=range Rb.v)
    (hQF:Q '' X=Y)
    (hRay:∀u∈Prod.fst '' actualRayLandingPairs hd a X,∀t:ℝ,0<t→
      Q (rayPt (fun p=>globalChi d hd p.1 p.2) a u t)=
        rayPt (fun p=>globalChi d hd p.1 p.2) b u t):
    ∃k:ℤ,A'=A+k∧B'=B+k ∧
      (∀j:Fin d,Rb.Uall j=Ra.Uall j+k∧Rb.Vall j=Ra.Vall j+k)∧
      (∀j:Fin d,∃u z:ℂ,(u,z)∈actualRayLandingPairs hd a X∧
        (u,Q z)∈actualRayLandingPairs hd b Y∧C.Ca.J z=Ra.v j∧C.Cb.J (Q z)=Rb.v j∧
        Tendsto (fun t=>globalPhi d hd C.Ca.a
          (C.Ca.J (rayPt (fun p=>globalChi d hd p.1 p.2) a u t))) (𝓝[>]0) (𝓝 (phaseAngle (Ra.Uall j)))∧
        Tendsto (fun t=>globalPhi d hd C.Cb.a
          (C.Cb.J (rayPt (fun p=>globalChi d hd p.1 p.2) b u t))) (𝓝[>]0) (𝓝 (phaseAngle (Ra.Uall j))))∧
      (∀j:Fin d,∃u z:ℂ,(u,z)∈actualRayLandingPairs hd a X∧
        (u,Q z)∈actualRayLandingPairs hd b Y∧C.Ca.J z=Ra.w j∧C.Cb.J (Q z)=Rb.w j∧
        Tendsto (fun t=>globalPhi d hd C.Ca.a
          (C.Ca.J (rayPt (fun p=>globalChi d hd p.1 p.2) a u t))) (𝓝[>]0) (𝓝 (phaseAngle (Ra.Vall j)))∧
        Tendsto (fun t=>globalPhi d hd C.Cb.a
          (C.Cb.J (rayPt (fun p=>globalChi d hd p.1 p.2) b u t))) (𝓝[>]0) (𝓝 (phaseAngle (Ra.Vall j)))):=by
  have hM:=actual_paired_model_raw_fiber_phase_match hd ha hb C P hAligned hJa hJb
    hα hβ hInf hInG Q hX hY hA hB hQF hRay
  have hL(j:Fin d):(phaseAngle (Ra.Uall j),Ra.v j)∈actualRayLandingPairs hd C.Ca.a (C.Ca.J '' X):=
    ⟨norm_phaseAngle _,hImgA.symm ▸ mem_range_self j,Ra.vLand j⟩
  have hR(j:Fin d):(phaseAngle (Ra.Vall j),Ra.w j)∈actualRayLandingPairs hd C.Ca.a (C.Ca.J '' X):=by
    have he:range Ra.w=range Ra.v:=Ra.wFiber.trans Ra.vFiber.symm
    exact ⟨norm_phaseAngle _,hImgA.symm ▸ he ▸ mem_range_self j,Ra.wLand j⟩
  have hRight(j:Fin d):∃l:Fin d,Ra.Uall j∈landingAngles d hd C.Cb.a (Rb.v l):=by
    obtain ⟨u,z,_,_,_,h,_,_⟩:=hM _ _ (hL j)
    have hx:C.Cb.J (Q z)∈range Rb.v:=hImgB ▸ h.2.1
    obtain ⟨l,hl⟩:=hx
    exact ⟨l,by rw[hl];exact h.2.2⟩
  obtain ⟨k,hkA,hkB,hShift⟩:=actual_paired_raw_census_repelling_target hd hn C.Cb.ha hy Ra Rb
    hBA hBA' hAB hAB' hPA hPB hRight
  refine ⟨k,hkA,hkB,hShift,?_,?_⟩
  · intro j
    obtain ⟨u,z,hz,hz',hJ,hLand,hLimA,hLimB⟩:=hM _ _ (hL j)
    have hPhase:phaseAngle (Rb.Uall j)=phaseAngle (Ra.Uall j):=by
      rw[(hShift j).1,phaseAngle_add_int]
    have he:C.Cb.J (Q z)=Rb.v j:=tendsto_nhds_unique hLand.2.2
      (by simpa only[GeneralMultibrot.ActualRayReturnOrder.landingAngles, Set.mem_setOf_eq,hPhase] using Rb.vLand j)
    exact ⟨u,z,hz,hz',hJ,he,hLimA,hLimB⟩
  · intro j
    obtain ⟨u,z,hz,hz',hJ,hLand,hLimA,hLimB⟩:=hM _ _ (hR j)
    have hPhase:phaseAngle (Rb.Vall j)=phaseAngle (Ra.Vall j):=by
      rw[(hShift j).2,phaseAngle_add_int]
    have he:C.Cb.J (Q z)=Rb.w j:=tendsto_nhds_unique hLand.2.2
      (by simpa only[GeneralMultibrot.ActualRayReturnOrder.landingAngles, Set.mem_setOf_eq,hPhase] using Rb.wLand j)
    exact ⟨u,z,hz,hz',hJ,he,hLimA,hLimB⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
